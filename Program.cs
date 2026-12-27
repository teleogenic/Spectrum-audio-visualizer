using System.Diagnostics;
using System.Drawing.Drawing2D;
using System.Text.Json;
using NAudio.Wave;
using NAudio.Dsp;
using NAudio.CoreAudioApi;

namespace Spectrum;

internal static class Program
{
    [STAThread]
    private static void Main()
    {
        Application.EnableVisualStyles();
        Application.SetCompatibleTextRenderingDefault(false);
        Application.Run(new SpectrumForm());
    }
}

public sealed class SpectrumForm : Form
{
    private const int Bands = 64, FftSize = 2048, FftBits = 11, WavePoints = 512;
    private const float MinDb = -80f, MaxDb = 0f;
    private readonly object audioLock = new();
    private readonly float[] samples = new float[FftSize];
    private readonly float[] targets = new float[Bands], levels = new float[Bands];
    private readonly float[] previousLevels = new float[Bands], peaks = new float[Bands];
    private readonly int[] peakHold = new int[Bands];
    private readonly float[] waveform = new float[WavePoints], displayWave = new float[WavePoints];
    private readonly PointF[] oscilloscopePoints = new PointF[WavePoints];
    private Bitmap? staticBackground;
    private int backgroundTheme = -1;
    private SolidBrush[]? trailBrushes, outerGlowBrushes, innerGlowBrushes, peakGlowBrushes;
    private Color[]? cachedBandColors;
    private int brushTheme = -1;
    private readonly SolidBrush barTopBrush = new(Color.FromArgb(220, 230, 250, 255));
    private readonly SolidBrush barPeakBrush = new(Color.FromArgb(240, 235, 250, 255));

    private readonly float[] stereoTargets = new float[2], stereoLevels = new float[2];
    private readonly float[] stereoPeaks = new float[2];
    private readonly int[] stereoPeakHold = new int[2];

    // Reusable FFT buffers and Hann window: no allocations per FFT.
    private readonly Complex[] fft = new Complex[FftSize];
    private readonly float[] spectrum = new float[FftSize / 2];
    private readonly float[] hann = new float[FftSize];
    private readonly int[] bandStarts = new int[Bands], bandEnds = new int[Bands];
    private double windowSum;
    private int samplePosition, sampleRate = 48000, themeIndex;
    private float beatCooldown;
    private float bassLevel, bassAverage, bassEnvelope, bassPulse;
    private float previousBassLevel, pendingBassTransient, bassTransient, beatFlash, beatRing = 1f;
    private WasapiLoopbackCapture? capture;
    private string? deviceId;
    private DateTime lastAudioData = DateTime.UtcNow, lastDeviceCheck = DateTime.MinValue;
    private CancellationTokenSource? animationCancellation;
    private const double TargetFrameSeconds = 1.0 / 60.0;
    private bool fullscreen;
    private Rectangle oldBounds;
    private FormBorderStyle oldBorder;
    private readonly string[] themeNames = { "CYAN / MAGENTA", "CLASSIC GREEN", "AMBER" };

    private static readonly string SettingsPath = Path.Combine(
        Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData),
        "Spectrum", "settings.json");

    private sealed class SavedSettings
    {
        public int X { get; set; }
        public int Y { get; set; }
        public int Width { get; set; } = 1100;
        public int Height { get; set; } = 650;
        public int Theme { get; set; }
        public bool Fullscreen { get; set; }
        public bool Maximized { get; set; }
    }

    private struct SpectrumLayout
    {
        public float Margin, Scale, HeaderY;
        public RectangleF Oscilloscope, Spectrum;
        public float BassCenterX, BassCenterY, SpectrumBaseline, SpectrumHeight;
        public float FrequencyY, StereoY, StatusY, HelpY;
    }

    private SpectrumLayout CalculateLayout(int w, int h)
    {
        float scale = Math.Clamp(Math.Min(w / 1100f, h / 650f), 0.55f, 1.8f);
        float margin = Math.Clamp(w * 0.04f, 20f, 80f);
        float contentWidth = w - margin * 2;
        return new SpectrumLayout
        {
            Margin = margin, Scale = scale, HeaderY = h * 0.035f,
            Oscilloscope = new RectangleF(margin, h * 0.15f, contentWidth, h * 0.28f),
            BassCenterX = w / 2f, BassCenterY = h * 0.50f,
            Spectrum = new RectangleF(margin, h * 0.45f, contentWidth, h * 0.34f),
            SpectrumBaseline = h * 0.79f, SpectrumHeight = h * 0.34f,
            FrequencyY = h * 0.805f, StereoY = h * 0.865f,
            StatusY = h * 0.925f, HelpY = h * 0.958f
        };
    }

    public SpectrumForm()
    {
        Text = "Spectrum";
        ClientSize = new Size(1100, 650);
        MinimumSize = new Size(640, 360);
        BackColor = Color.FromArgb(5, 7, 18);
        ForeColor = Color.White;
        DoubleBuffered = true;
        KeyPreview = true;
        SetStyle(ControlStyles.AllPaintingInWmPaint | ControlStyles.UserPaint |
                 ControlStyles.OptimizedDoubleBuffer | ControlStyles.ResizeRedraw, true);
        InitializeFft();
        LoadSettings();
        KeyDown += OnKeyDown;
        Shown += (_, _) =>
        {
            StartAudio();
            animationCancellation = new CancellationTokenSource();
            _ = RunAnimationAsync(animationCancellation.Token);
        };
        FormClosing += (_, _) =>
        {
            animationCancellation?.Cancel();
            SaveSettings();
            StopAudio();
            staticBackground?.Dispose();
            DisposeBandBrushes();
            barTopBrush.Dispose();
            barPeakBrush.Dispose();
        };
    }

    // Stopwatch-paced loop on the WinForms UI synchronization context.
    // Task.Delay yields to Windows messages instead of busy-spinning.
    private async Task RunAnimationAsync(CancellationToken token)
    {
        long previousUpdate = Stopwatch.GetTimestamp();
        long nextFrame = previousUpdate;
        long intervalTicks = (long)(Stopwatch.Frequency * TargetFrameSeconds);
        try
        {
            while (!token.IsCancellationRequested && !IsDisposed)
            {
                long now = Stopwatch.GetTimestamp();
                long remaining = nextFrame - now;
                if (remaining > 0)
                {
                    double remainingMs = remaining * 1000.0 / Stopwatch.Frequency;
                    await Task.Delay(remainingMs > 2.0 ?
                        Math.Max(1, (int)(remainingMs - 1.0)) : 1, token);
                    continue;
                }

                float elapsed = (float)((now - previousUpdate) /
                    (double)Stopwatch.Frequency);
                previousUpdate = now;
                // Prevent a large jump after a pause or window drag.
                elapsed = Math.Clamp(elapsed, 0.001f, 0.10f);
                float frameUnits = elapsed * 60f;

                CheckAudioDevice();
                UpdateAnimation(frameUnits);
                Invalidate();

                nextFrame += intervalTicks;
                if (nextFrame < now - intervalTicks)
                    nextFrame = now + intervalTicks;
            }
        }
        catch (OperationCanceledException) { }
    }

    private static float Blend(float perFrame, float frameUnits) =>
        1f - MathF.Pow(1f - perFrame, frameUnits);

    private void InitializeFft()
    {
        windowSum = 0;
        for (int i = 0; i < FftSize; i++)
        {
            hann[i] = (float)(0.5 * (1.0 - Math.Cos(2.0 * Math.PI * i / (FftSize - 1))));
            windowSum += hann[i];
        }
        RebuildBandRanges();
    }

    private void RebuildBandRanges()
    {
        const double minFreq = 30.0;
        double maxFreq = Math.Min(18000.0, sampleRate / 2.0);
        for (int band = 0; band < Bands; band++)
        {
            double f1 = minFreq * Math.Pow(maxFreq / minFreq, band / (double)Bands);
            double f2 = minFreq * Math.Pow(maxFreq / minFreq, (band + 1) / (double)Bands);
            int start = Math.Clamp((int)(f1 * FftSize / sampleRate), 1, spectrum.Length - 1);
            bandStarts[band] = start;
            bandEnds[band] = Math.Clamp((int)(f2 * FftSize / sampleRate), start + 1, spectrum.Length);
        }
    }

    private void LoadSettings()
    {
        try
        {
            if (!File.Exists(SettingsPath)) return;
            var saved = JsonSerializer.Deserialize<SavedSettings>(File.ReadAllText(SettingsPath));
            if (saved == null) return;
            themeIndex = Math.Clamp(saved.Theme, 0, themeNames.Length - 1);
            var bounds = new Rectangle(saved.X, saved.Y,
                Math.Clamp(saved.Width, 640, 10000), Math.Clamp(saved.Height, 360, 10000));
            bool visible = false;
            foreach (Screen screen in Screen.AllScreens)
            {
                Rectangle intersection = Rectangle.Intersect(bounds, screen.WorkingArea);
                if (intersection.Width >= 100 && intersection.Height >= 80) { visible = true; break; }
            }
            if (visible)
            {
                StartPosition = FormStartPosition.Manual;
                Bounds = bounds;
            }
            if (saved.Fullscreen)
            {
                // Enter fullscreen after the form is shown.
                Shown += (_, _) => { if (!fullscreen) ToggleFullscreen(); };
            }
            else if (saved.Maximized)
            {
                WindowState = FormWindowState.Maximized;
            }
        }
        catch { /* Invalid settings: use defaults. */ }
    }

    private void SaveSettings()
    {
        try
        {
            Rectangle bounds = fullscreen ? oldBounds :
                WindowState == FormWindowState.Normal ? Bounds : RestoreBounds;
            if (bounds.Width < 640 || bounds.Height < 360) bounds = new Rectangle(100, 100, 1100, 650);
            var saved = new SavedSettings
            {
                X = bounds.X, Y = bounds.Y, Width = bounds.Width, Height = bounds.Height,
                Theme = themeIndex, Fullscreen = fullscreen,
                Maximized = !fullscreen && WindowState == FormWindowState.Maximized
            };
            Directory.CreateDirectory(Path.GetDirectoryName(SettingsPath)!);
            File.WriteAllText(SettingsPath, JsonSerializer.Serialize(saved,
                new JsonSerializerOptions { WriteIndented = true }));
        }
        catch { /* Settings failure must not prevent exit. */ }
    }

    private void StartAudio()
    {
        StopAudio();
        try
        {
            using var enumerator = new MMDeviceEnumerator();
            using var device = enumerator.GetDefaultAudioEndpoint(DataFlow.Render, Role.Multimedia);
            deviceId = device.ID;
            var newCapture = new WasapiLoopbackCapture();
            sampleRate = newCapture.WaveFormat.SampleRate;
            RebuildBandRanges();
            lock (audioLock)
            {
                samplePosition = 0;
                Array.Clear(samples); Array.Clear(targets); Array.Clear(waveform);
                Array.Clear(stereoTargets);
                bassLevel = bassAverage = bassEnvelope = bassPulse = 0;
                previousBassLevel = pendingBassTransient = bassTransient = beatFlash = 0;
                beatRing = 1f; beatCooldown = 0;
            }
            capture = newCapture;
            capture.DataAvailable += OnAudioData;
            capture.StartRecording();
            lastAudioData = DateTime.UtcNow;
        }
        catch { StopAudio(); }
    }

    private void StopAudio()
    {
        var old = capture;
        capture = null;
        if (old == null) return;
        try { old.DataAvailable -= OnAudioData; old.StopRecording(); old.Dispose(); }
        catch { try { old.Dispose(); } catch { } }
    }

    private void CheckAudioDevice()
    {
        if ((DateTime.UtcNow - lastDeviceCheck).TotalSeconds < 2) return;
        lastDeviceCheck = DateTime.UtcNow;
        try
        {
            using var enumerator = new MMDeviceEnumerator();
            using var device = enumerator.GetDefaultAudioEndpoint(DataFlow.Render, Role.Multimedia);
            if (capture == null || device.ID != deviceId) StartAudio();
        }
        catch { StopAudio(); }
    }

    private void OnAudioData(object? sender, WaveInEventArgs e)
    {
        var current = capture;
        if (current == null || sender != current) return;
        var format = current.WaveFormat;
        int channels = format.Channels, bits = format.BitsPerSample;
        int bytesPerSample = bits / 8, frameSize = bytesPerSample * channels;
        if (frameSize <= 0 || channels <= 0) return;
        if (!((format.Encoding == WaveFormatEncoding.IeeeFloat && bits == 32) ||
              (format.Encoding == WaveFormatEncoding.Pcm && (bits == 16 || bits == 32)))) return;
        float leftSum = 0, rightSum = 0;
        int frames = 0;
        lock (audioLock)
        {
            lastAudioData = DateTime.UtcNow;
            for (int offset = 0; offset + frameSize <= e.BytesRecorded; offset += frameSize)
            {
                float mono = 0, left = 0, right = 0;
                for (int ch = 0; ch < channels; ch++)
                {
                    int pos = offset + ch * bytesPerSample;
                    float value = format.Encoding == WaveFormatEncoding.IeeeFloat
                        ? BitConverter.ToSingle(e.Buffer, pos)
                        : bits == 16 ? BitConverter.ToInt16(e.Buffer, pos) / 32768f
                        : BitConverter.ToInt32(e.Buffer, pos) / 2147483648f;
                    if (ch == 0) left = value;
                    if (ch == 1) right = value;
                    mono += value;
                }
                mono /= channels;
                if (channels == 1) right = left;
                leftSum += left * left;
                rightSum += right * right;
                frames++;
                samples[samplePosition++] = mono;
                if (samplePosition >= FftSize)
                {
                    CalculateFFT();
                    UpdateWaveform();
                    samplePosition = 0;
                }
            }
            if (frames > 0)
            {
                stereoTargets[0] = Math.Clamp(MathF.Sqrt(leftSum / frames) * 4f, 0f, 1f);
                stereoTargets[1] = Math.Clamp(MathF.Sqrt(rightSum / frames) * 4f, 0f, 1f);
            }
        }
    }

    private void UpdateWaveform()
    {
        int start = 0;
        float best = float.MaxValue;
        for (int i = 1; i < FftSize - WavePoints; i++)
        {
            if (samples[i - 1] <= 0 && samples[i] > 0)
            {
                float difference = Math.Abs(samples[i]);
                if (difference < best) { best = difference; start = i; }
            }
        }
        for (int i = 0; i < WavePoints; i++) waveform[i] = samples[start + i];
    }

    private void CalculateFFT()
    {
        for (int i = 0; i < FftSize; i++)
        {
            fft[i].X = samples[i] * hann[i];
            fft[i].Y = 0;
        }
        FastFourierTransform.FFT(true, FftBits, fft);
        for (int i = 1; i < spectrum.Length; i++)
        {
            double real = fft[i].X, imag = fft[i].Y;
            double magnitude = Math.Sqrt(real * real + imag * imag);
            // ORIGINAL display normalization: do not change this factor.
            spectrum[i] = (float)(magnitude * FftSize * 2.0 / windowSum);
        }
        for (int band = 0; band < Bands; band++)
        {
            int start = bandStarts[band], end = bandEnds[band];
            double sum = 0;
            for (int i = start; i < end; i++) sum += spectrum[i];
            double amplitude = sum / (end - start);
            double db = 20.0 * Math.Log10(Math.Max(amplitude, 1e-12));
            targets[band] = Math.Clamp((float)((db - MinDb) / (MaxDb - MinDb)), 0f, 1f);
        }
        float sumBass = 0;
        for (int i = 0; i < 12; i++) sumBass += targets[i];
        float newBass = Math.Clamp(sumBass / 12f, 0f, 1f);
        float rise = Math.Max(0f, newBass - previousBassLevel);
        pendingBassTransient = Math.Max(pendingBassTransient, Math.Clamp(rise * 7f, 0f, 1f));
        bassLevel = newBass;
        previousBassLevel = newBass;
    }

    private void UpdateAnimation(float frameUnits)
    {
        lock (audioLock)
        {
            if ((DateTime.UtcNow - lastAudioData).TotalMilliseconds > 200)
            {
                Array.Clear(targets); Array.Clear(waveform); Array.Clear(stereoTargets);
                bassLevel = previousBassLevel = pendingBassTransient = 0;
            }
            for (int i = 0; i < Bands; i++)
            {
                previousLevels[i] = levels[i];
                float target = targets[i];
                levels[i] += (target - levels[i]) * Blend(target > levels[i] ? 0.55f : 0.12f, frameUnits);
                if (levels[i] >= peaks[i]) { peaks[i] = levels[i]; peakHold[i] = 18; }
                else if (peakHold[i] > 0) peakHold[i] -= Math.Max(1, (int)MathF.Round(frameUnits));
                else peaks[i] = Math.Max(levels[i], peaks[i] - 0.007f * frameUnits);
            }
            for (int ch = 0; ch < 2; ch++)
            {
                float target = stereoTargets[ch];
                stereoLevels[ch] += (target - stereoLevels[ch]) * Blend(target > stereoLevels[ch] ? 0.45f : 0.12f, frameUnits);
                if (stereoLevels[ch] >= stereoPeaks[ch])
                { stereoPeaks[ch] = stereoLevels[ch]; stereoPeakHold[ch] = 18; }
                else if (stereoPeakHold[ch] > 0) stereoPeakHold[ch] -= Math.Max(1, (int)MathF.Round(frameUnits));
                else stereoPeaks[ch] = Math.Max(stereoLevels[ch], stereoPeaks[ch] - 0.008f * frameUnits);
            }
            float adjustedBass = bassLevel;
            float incoming = pendingBassTransient;
            pendingBassTransient = 0;
            bassTransient = Math.Max(incoming, bassTransient * MathF.Pow(0.70f, frameUnits));
            bassAverage += (adjustedBass - bassAverage) * Blend(0.025f, frameUnits);
            if (adjustedBass > bassEnvelope)
                bassEnvelope += (adjustedBass - bassEnvelope) * Blend(0.90f, frameUnits);
            else bassEnvelope *= MathF.Pow(0.82f, frameUnits);
            if (beatCooldown > 0) beatCooldown = Math.Max(0f, beatCooldown - frameUnits);
            // 2G Membrane Attack: selective shockwaves at 0.18.
            bool beat = incoming > 0.18f && adjustedBass > 0.25f &&
                        adjustedBass > bassAverage * 1.25f && beatCooldown == 0;
            if (beat)
            {
                beatFlash = 1f;
                beatRing = 0f;
                beatCooldown = 22;
            }
            beatFlash *= MathF.Pow(0.84f, frameUnits);
            beatRing = Math.Min(1f, beatRing + 0.055f * frameUnits);
            bassPulse = Math.Clamp(bassEnvelope * 0.55f + bassTransient * 0.85f +
                                   beatFlash * 0.65f, 0f, 1f);
            for (int i = 0; i < WavePoints; i++)
                displayWave[i] += (waveform[i] - displayWave[i]) * Blend(0.65f, frameUnits);
        }
    }

    protected override void OnPaint(PaintEventArgs e)
    {
        base.OnPaint(e);
        Graphics g = e.Graphics;
        g.SmoothingMode = SmoothingMode.AntiAlias;
        g.CompositingQuality = CompositingQuality.HighSpeed;
        int w = ClientSize.Width, h = ClientSize.Height;
        if (w <= 0 || h <= 0) return;
        SpectrumLayout layout = CalculateLayout(w, h);
        DrawCachedBackground(g, w, h);
        DrawBassPulse(g, layout, w, h);
        DrawOscilloscope(g, layout);
        DrawSpectrum(g, layout);
        DrawFrequencyScale(g, layout);
        DrawStereoMeters(g, layout);
        DrawLabels(g, layout);
    }

    private void DrawCachedBackground(Graphics g, int w, int h)
    {
        if (staticBackground == null || staticBackground.Width != w ||
            staticBackground.Height != h || backgroundTheme != themeIndex)
        {
            staticBackground?.Dispose();
            staticBackground = new Bitmap(w, h);
            using (Graphics bg = Graphics.FromImage(staticBackground))
            {
                bg.SmoothingMode = SmoothingMode.AntiAlias;
                DrawBackground(bg, w, h);
                DrawGrid(bg, w, h);
            }
            backgroundTheme = themeIndex;
        }
        g.DrawImageUnscaled(staticBackground, 0, 0);
    }

    private static void DisposeBrushArray(SolidBrush[]? brushes)
    {
        if (brushes == null) return;
        foreach (var brush in brushes) brush.Dispose();
    }

    private void DisposeBandBrushes()
    {
        DisposeBrushArray(trailBrushes);
        DisposeBrushArray(outerGlowBrushes);
        DisposeBrushArray(innerGlowBrushes);
        DisposeBrushArray(peakGlowBrushes);
        trailBrushes = outerGlowBrushes = innerGlowBrushes = peakGlowBrushes = null;
        cachedBandColors = null;
        brushTheme = -1;
    }

    private void EnsureBandBrushes()
    {
        if (brushTheme == themeIndex && cachedBandColors != null) return;
        DisposeBandBrushes();
        cachedBandColors = new Color[Bands];
        trailBrushes = new SolidBrush[Bands];
        outerGlowBrushes = new SolidBrush[Bands];
        innerGlowBrushes = new SolidBrush[Bands];
        peakGlowBrushes = new SolidBrush[Bands];
        for (int i = 0; i < Bands; i++)
        {
            Color c = ThemeColor(i / (float)Bands);
            cachedBandColors[i] = c;
            trailBrushes[i] = new SolidBrush(Color.FromArgb(35, c));
            outerGlowBrushes[i] = new SolidBrush(Color.FromArgb(18, c));
            innerGlowBrushes[i] = new SolidBrush(Color.FromArgb(45, c));
            peakGlowBrushes[i] = new SolidBrush(Color.FromArgb(60, c));
        }
        brushTheme = themeIndex;
    }

    private void DrawBackground(Graphics g, int w, int h)
    {
        Color bottom = themeIndex switch
        {
            1 => Color.FromArgb(3, 20, 9),
            2 => Color.FromArgb(25, 12, 3),
            _ => Color.FromArgb(18, 7, 35)
        };
        using var brush = new LinearGradientBrush(new Rectangle(0, 0, w, h),
            Color.FromArgb(4, 6, 18), bottom, LinearGradientMode.Vertical);
        g.FillRectangle(brush, 0, 0, w, h);
    }

    private void DrawGrid(Graphics g, int w, int h)
    {
        using var pen = new Pen(Color.FromArgb(20, ThemeColor(0.2f)));
        for (int y = 40; y < h; y += 40) g.DrawLine(pen, 0, y, w, y);
        for (int x = 40; x < w; x += 40) g.DrawLine(pen, x, 0, x, h);
    }

    private void DrawBassPulse(Graphics g, SpectrumLayout layout, int w, int h)
    {
        float pulse = Math.Clamp(bassPulse, 0f, 1f);
        if (pulse < 0.015f && beatRing >= 1f) return;
        float cx = layout.BassCenterX, cy = layout.BassCenterY;
        float size = Math.Min(w, h);
        Color yellow = Color.FromArgb(255, 220, 40);
        Color brightYellow = Color.FromArgb(255, 250, 170);
        float radius = size * (0.07f + MathF.Pow(pulse, 0.7f) * 0.25f);
        if (pulse >= 0.015f)
        {
            // Twelve translucent concentric layers: the 2G membrane effect.
            for (int i = 12; i >= 1; i--)
            {
                float r = radius * i / 12f;
                float intensity = 1f - i / 13f;
                int alpha = Math.Clamp((int)(pulse * 30f * intensity), 0, 255);
                using var brush = new SolidBrush(Color.FromArgb(alpha, yellow));
                g.FillEllipse(brush, cx - r, cy - r, r * 2f, r * 2f);
            }
            float coreRadius = radius * (0.055f + pulse * 0.043f);
            int coreAlpha = Math.Clamp((int)(pulse * 190f), 0, 255);
            using var coreBrush = new SolidBrush(Color.FromArgb(coreAlpha, brightYellow));
            g.FillEllipse(coreBrush, cx - coreRadius, cy - coreRadius,
                coreRadius * 2f, coreRadius * 2f);
        }
        if (beatRing < 1f)
        {
            float eased = 1f - MathF.Pow(1f - beatRing, 3f);
            float ringRadius = size * (0.07f + eased * 0.38f);
            float fade = MathF.Pow(1f - beatRing, 2f);
            int alpha = Math.Clamp((int)(fade * 255f), 0, 255);
            using var ringGlow = new Pen(Color.FromArgb(alpha / 4, yellow),
                (12f + beatFlash * 8f) * layout.Scale);
            using var ringPen = new Pen(Color.FromArgb(alpha, yellow),
                (2f + beatFlash * 4f) * layout.Scale);
            g.DrawEllipse(ringGlow, cx - ringRadius, cy - ringRadius,
                ringRadius * 2f, ringRadius * 2f);
            g.DrawEllipse(ringPen, cx - ringRadius, cy - ringRadius,
                ringRadius * 2f, ringRadius * 2f);
        }
    }

    private void DrawOscilloscope(Graphics g, SpectrumLayout layout)
    {
        RectangleF area = layout.Oscilloscope;
        float centerY = area.Y + area.Height / 2f;
        float amplitude = area.Height * 0.5f;
        PointF[] points = oscilloscopePoints;
        for (int i = 0; i < WavePoints; i++)
        {
            float x = area.X + i / (float)(WavePoints - 1) * area.Width;
            float sample = MathF.Tanh(displayWave[i] * 6.0f);
            points[i] = new PointF(x, centerY - sample * amplitude);
        }
        Color color = ThemeColor(0.15f);
        GraphicsState state = g.Save();
        g.SetClip(area);
        using (var glow = new Pen(Color.FromArgb(35, color), Math.Max(3f, 10f * layout.Scale)))
        { glow.LineJoin = LineJoin.Round; g.DrawLines(glow, points); }
        using (var line = new Pen(Color.FromArgb(230, color), Math.Max(1f, 2f * layout.Scale)))
        { line.LineJoin = LineJoin.Round; g.DrawLines(line, points); }
        g.Restore(state);
    }

    private void DrawSpectrum(Graphics g, SpectrumLayout layout)
    {
        EnsureBandBrushes();
        RectangleF area = layout.Spectrum;
        float bandWidth = area.Width / Bands;
        float gap = Math.Max(1f, bandWidth * 0.18f);
        float centerY = layout.SpectrumBaseline, maxHeight = layout.SpectrumHeight;
        using var baselinePen = new Pen(Color.FromArgb(100, ThemeColor(0.1f)), 1);
        g.DrawLine(baselinePen, area.Left, centerY, area.Right, centerY);
        for (int i = 0; i < Bands; i++)
        {
            float x = area.Left + i * bandWidth;
            float barWidth = Math.Max(1f, bandWidth - gap);
            float level = levels[i], barHeight = level * maxHeight;
            Color color = cachedBandColors![i];
            float trailHeight = Math.Max(previousLevels[i], level) * maxHeight;
            if (trailHeight > barHeight + 1)
            {
                g.FillRectangle(trailBrushes![i], x, centerY - trailHeight, barWidth, trailHeight);
            }
            if (barHeight < 1) continue;
            RectangleF rect = new RectangleF(x, centerY - barHeight, barWidth, barHeight);
            float glowSize = Math.Max(1f, 4f * layout.Scale);
            g.FillRectangle(outerGlowBrushes![i], x - glowSize, centerY - barHeight - glowSize,
                barWidth + glowSize * 2, barHeight + glowSize * 2);
            g.FillRectangle(innerGlowBrushes![i], x - 1, centerY - barHeight - 1,
                barWidth + 2, barHeight + 2);
            using (var brush = new LinearGradientBrush(rect, Color.FromArgb(255, color),
                Color.FromArgb(100, color), LinearGradientMode.Vertical))
                g.FillRectangle(brush, rect);
            g.FillRectangle(barTopBrush, x, centerY - barHeight,
                barWidth, Math.Max(1f, 2f * layout.Scale));
            float peakY = centerY - peaks[i] * maxHeight;
            g.FillRectangle(peakGlowBrushes![i], x - 1, peakY - 3, barWidth + 2, 5);
            g.FillRectangle(barPeakBrush, x, peakY - 2, barWidth, 2);
            float reflectionHeight = Math.Min(barHeight * 0.15f, layout.SpectrumHeight * 0.10f);
            if (reflectionHeight > 1)
            {
                RectangleF reflection = new RectangleF(x, centerY + 2, barWidth, reflectionHeight);
                using var reflectionBrush = new LinearGradientBrush(reflection,
                    Color.FromArgb(50, color), Color.FromArgb(0, color), LinearGradientMode.Vertical);
                g.FillRectangle(reflectionBrush, reflection);
            }
        }
    }

    private void DrawFrequencyScale(Graphics g, SpectrumLayout layout)
    {
        float margin = layout.Margin, width = layout.Spectrum.Width, y = layout.FrequencyY;
        double minFreq = 30, maxFreq = Math.Min(18000, sampleRate / 2.0);
        int[] frequencies = { 50, 100, 500, 1000, 5000, 10000 };
        using var font = new Font("Consolas", Math.Max(6f, 8f * layout.Scale), FontStyle.Regular);
        using var brush = new SolidBrush(Color.FromArgb(130, 170, 190, 210));
        using var pen = new Pen(Color.FromArgb(80, ThemeColor(0.3f)));
        foreach (int frequency in frequencies)
        {
            if (frequency >= maxFreq) continue;
            double position = Math.Log(frequency / minFreq) / Math.Log(maxFreq / minFreq);
            float x = margin + (float)position * width;
            g.DrawLine(pen, x, y - 5 * layout.Scale, x, y);
            string label = frequency >= 1000 ? $"{frequency / 1000}k" : frequency.ToString();
            SizeF size = g.MeasureString(label, font);
            g.DrawString(label, font, brush, x - size.Width / 2, y);
        }
    }

    private void DrawStereoMeters(Graphics g, SpectrumLayout layout)
    {
        float centerX = layout.Spectrum.Left + layout.Spectrum.Width / 2f;
        float y = layout.StereoY;
        float meterWidth = Math.Min(layout.Spectrum.Width * 0.28f, 290f * layout.Scale);
        float meterHeight = Math.Max(3f, 7f * layout.Scale);
        float centerGap = Math.Max(12f, 24f * layout.Scale);
        Color color = ThemeColor(0.35f);
        using var font = new Font("Consolas", Math.Max(7f, 9f * layout.Scale), FontStyle.Bold);
        using var labelBrush = new SolidBrush(Color.FromArgb(150, 190, 210, 230));
        using (var centerPen = new Pen(Color.FromArgb(90, color), 1))
            g.DrawLine(centerPen, centerX, y - 6 * layout.Scale,
                centerX, y + meterHeight + 6 * layout.Scale);
        for (int ch = 0; ch < 2; ch++)
        {
            bool left = ch == 0;
            float x = left ? centerX - centerGap / 2f - meterWidth : centerX + centerGap / 2f;
            string label = left ? "L" : "R";
            float labelX = left ? centerX - centerGap / 2f - 13 * layout.Scale
                                : centerX + centerGap / 2f + 3 * layout.Scale;
            g.DrawString(label, font, labelBrush, labelX, y - 18 * layout.Scale);
            using (var background = new SolidBrush(Color.FromArgb(65, 30, 40, 55)))
                g.FillRectangle(background, x, y, meterWidth, meterHeight);
            float levelWidth = stereoLevels[ch] * meterWidth;
            float fillX = left ? x + meterWidth - levelWidth : x;
            if (levelWidth > 1)
            {
                using var glow = new SolidBrush(Color.FromArgb(35, color));
                g.FillRectangle(glow, fillX - 1, y - 1, levelWidth + 2, meterHeight + 2);
            }
            using (var brush = new SolidBrush(Color.FromArgb(210, color)))
                g.FillRectangle(brush, fillX, y, levelWidth, meterHeight);
            float peakX = left ? x + meterWidth - stereoPeaks[ch] * meterWidth
                               : x + stereoPeaks[ch] * meterWidth;
            using (var peakBrush = new SolidBrush(Color.FromArgb(220, 230, 245, 255)))
                g.FillRectangle(peakBrush, peakX - 1, y - 1, 2, meterHeight + 2);
        }
    }

    private void DrawLabels(Graphics g, SpectrumLayout layout)
    {
        float titleSize = Math.Max(12f, 19f * layout.Scale);
        float smallSize = Math.Max(7f, 10f * layout.Scale);
        using var titleFont = new Font("Consolas", titleSize, FontStyle.Bold);
        using var smallFont = new Font("Consolas", smallSize, FontStyle.Regular);
        using var titleBrush = new SolidBrush(Color.FromArgb(180, 220, 255));
        using var infoBrush = new SolidBrush(Color.FromArgb(110, 160, 200));
        float x = layout.Margin;
        g.DrawString("SPECTRUM", titleFont, titleBrush, x, layout.HeaderY);
        g.DrawString("64 BAND / FFT 2048 / SYSTEM AUDIO", smallFont, infoBrush,
            x, layout.HeaderY + 32 * layout.Scale);
        string status = $"THEME: {themeNames[themeIndex]}";
        g.DrawString(status, smallFont, infoBrush, x, layout.StatusY);
        g.DrawString("F11 FULLSCREEN | C THEME | ESC EXIT",
            smallFont, infoBrush, x, layout.HelpY);
    }

    private Color ThemeColor(float t)
    {
        t = Math.Clamp(t, 0, 1);
        switch (themeIndex)
        {
            case 1: return Color.FromArgb((int)(20 + t * 80), 255, (int)(70 + t * 80));
            case 2: return Color.FromArgb(255, (int)(190 - t * 90), (int)(30 + t * 20));
            default:
                if (t < 0.5f)
                {
                    float k = t * 2;
                    return Color.FromArgb((int)(220 * k), (int)(230 - 170 * k), 255);
                }
                float p = (t - 0.5f) * 2;
                return Color.FromArgb(220 + (int)(35 * p), (int)(60 + 30 * p),
                    255 - (int)(120 * p));
        }
    }

    private void OnKeyDown(object? sender, KeyEventArgs e)
    {
        if (e.KeyCode == Keys.F11) ToggleFullscreen();
        else if (e.KeyCode == Keys.Escape) Close();
        else if (e.KeyCode == Keys.C) themeIndex = (themeIndex + 1) % 3;
        e.Handled = true;
    }

    private void ToggleFullscreen()
    {
        if (!fullscreen)
        {
            oldBounds = WindowState == FormWindowState.Normal ? Bounds : RestoreBounds;
            oldBorder = FormBorderStyle;
            WindowState = FormWindowState.Normal;
            FormBorderStyle = FormBorderStyle.None;
            WindowState = FormWindowState.Maximized;
            fullscreen = true;
        }
        else
        {
            WindowState = FormWindowState.Normal;
            FormBorderStyle = oldBorder;
            Bounds = oldBounds;
            fullscreen = false;
        }
    }
}
