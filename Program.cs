using System;
using System.Drawing;
using System.Drawing.Drawing2D;
using System.Windows.Forms;
using NAudio.Wave;
using NAudio.Dsp;
using NAudio.CoreAudioApi;

namespace Spectrum;

internal static class Program
{
    [STAThread]
    static void Main()
    {
        Application.EnableVisualStyles();
        Application.SetCompatibleTextRenderingDefault(false);
        Application.Run(new SpectrumForm());
    }
}

public class SpectrumForm : Form
{
    private const int Bands = 64;
    private const int FftSize = 2048;
    private const int FftBits = 11;
    private const int WavePoints = 512;

    private readonly object audioLock = new();

    private readonly float[] samples = new float[FftSize];
    private readonly float[] targets = new float[Bands];
    private readonly float[] levels = new float[Bands];
    private readonly float[] previousLevels = new float[Bands];
    private readonly float[] peaks = new float[Bands];
    private readonly int[] peakHold = new int[Bands];

    private readonly float[] waveform = new float[WavePoints];
    private readonly float[] displayWave = new float[WavePoints];

    private readonly float[] stereoTargets = new float[2];
    private readonly float[] stereoLevels = new float[2];
    private readonly float[] stereoPeaks = new float[2];
    private readonly int[] stereoPeakHold = new int[2];

    private int samplePosition;
    private int sampleRate = 48000;

    private float sensitivity = 1f;
    private float bassSensitivity = 1f;

    private float bassLevel;
    private float bassAverage;
    private float bassEnvelope;
    private float bassPulse;

    private float beatFlash;
    private float beatRing = 1f;
    private int beatCooldown;

    private int themeIndex;

    private WasapiLoopbackCapture? capture;
    private string? deviceId;

    private DateTime lastAudioData = DateTime.UtcNow;
    private DateTime lastDeviceCheck = DateTime.MinValue;

    private readonly System.Windows.Forms.Timer timer;

    private bool fullscreen;
    private Rectangle oldBounds;
    private FormBorderStyle oldBorder;

    private readonly string[] themeNames =
    {
        "CYAN / MAGENTA",
        "CLASSIC GREEN",
        "AMBER"
    };

    // =====================================================
    // RESPONSIVE LAYOUT
    // =====================================================

    private struct SpectrumLayout
    {
        public float Margin;
        public float Scale;

        public float HeaderY;

        public RectangleF Oscilloscope;
        public RectangleF Spectrum;

        public float BassCenterX;
        public float BassCenterY;

        public float SpectrumBaseline;
        public float SpectrumHeight;

        public float FrequencyY;
        public float StereoY;

        public float StatusY;
        public float HelpY;
    }

    private SpectrumLayout CalculateLayout(int w, int h)
    {
        float scale = Math.Min(
            w / 1100f,
            h / 650f);

        scale = Math.Clamp(scale, 0.55f, 1.8f);

        float margin = Math.Clamp(
            w * 0.04f,
            20f,
            80f);

        float contentWidth = w - margin * 2;

        return new SpectrumLayout
        {
            Margin = margin,
            Scale = scale,

            HeaderY = h * 0.035f,

            Oscilloscope = new RectangleF(
                margin,
                h * 0.15f,
                contentWidth,
                h * 0.28f),

            BassCenterX = w / 2f,
            BassCenterY = h * 0.50f,

            Spectrum = new RectangleF(
                margin,
                h * 0.45f,
                contentWidth,
                h * 0.34f),

            SpectrumBaseline = h * 0.79f,
            SpectrumHeight = h * 0.34f,

            FrequencyY = h * 0.805f,
            StereoY = h * 0.865f,

            StatusY = h * 0.925f,
            HelpY = h * 0.958f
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

        SetStyle(
            ControlStyles.AllPaintingInWmPaint |
            ControlStyles.UserPaint |
            ControlStyles.OptimizedDoubleBuffer |
            ControlStyles.ResizeRedraw,
            true);

        KeyDown += OnKeyDown;

        timer = new System.Windows.Forms.Timer
        {
            Interval = 16
        };

        timer.Tick += (_, _) =>
        {
            CheckAudioDevice();
            UpdateAnimation();
            Invalidate();
        };

        Shown += (_, _) =>
        {
            StartAudio();
            timer.Start();
        };

        FormClosing += (_, _) =>
        {
            timer.Stop();
            StopAudio();
        };
    }

    // =====================================================
    // AUDIO
    // =====================================================

    private void StartAudio()
    {
        StopAudio();

        try
        {
            using var enumerator = new MMDeviceEnumerator();

            using var device = enumerator.GetDefaultAudioEndpoint(
                DataFlow.Render,
                Role.Multimedia);

            deviceId = device.ID;

            capture = new WasapiLoopbackCapture();

            sampleRate = capture.WaveFormat.SampleRate;

            capture.DataAvailable += OnAudioData;
            capture.StartRecording();

            lastAudioData = DateTime.UtcNow;
        }
        catch
        {
            StopAudio();
        }
    }

    private void StopAudio()
    {
        var oldCapture = capture;
        capture = null;

        if (oldCapture != null)
        {
            try
            {
                oldCapture.DataAvailable -= OnAudioData;
                oldCapture.StopRecording();
                oldCapture.Dispose();
            }
            catch
            {
            }
        }
    }

    private void CheckAudioDevice()
    {
        if ((DateTime.UtcNow - lastDeviceCheck).TotalSeconds < 2)
            return;

        lastDeviceCheck = DateTime.UtcNow;

        try
        {
            using var enumerator = new MMDeviceEnumerator();

            using var device = enumerator.GetDefaultAudioEndpoint(
                DataFlow.Render,
                Role.Multimedia);

            if (capture == null || device.ID != deviceId)
                StartAudio();
        }
        catch
        {
            StopAudio();
        }
    }

    private void OnAudioData(object? sender, WaveInEventArgs e)
    {
        if (capture == null)
            return;

        var format = capture.WaveFormat;

        int channels = format.Channels;
        int bits = format.BitsPerSample;
        int bytesPerSample = bits / 8;
        int frameSize = bytesPerSample * channels;

        if (frameSize <= 0 || channels <= 0)
            return;

        float leftSum = 0;
        float rightSum = 0;
        int stereoFrames = 0;

        lock (audioLock)
        {
            lastAudioData = DateTime.UtcNow;

            for (int offset = 0;
                 offset + frameSize <= e.BytesRecorded;
                 offset += frameSize)
            {
                float mono = 0;
                float left = 0;
                float right = 0;

                for (int ch = 0; ch < channels; ch++)
                {
                    int pos = offset + ch * bytesPerSample;

                    float value;

                    if (format.Encoding ==
                        WaveFormatEncoding.IeeeFloat && bits == 32)
                    {
                        value = BitConverter.ToSingle(e.Buffer, pos);
                    }
                    else if (format.Encoding ==
                             WaveFormatEncoding.Pcm && bits == 16)
                    {
                        value = BitConverter.ToInt16(e.Buffer, pos)
                                / 32768f;
                    }
                    else if (format.Encoding ==
                             WaveFormatEncoding.Pcm && bits == 32)
                    {
                        value = BitConverter.ToInt32(e.Buffer, pos)
                                / 2147483648f;
                    }
                    else
                    {
                        return;
                    }

                    if (ch == 0)
                        left = value;

                    if (ch == 1)
                        right = value;

                    mono += value;
                }

                mono /= channels;

                if (channels == 1)
                    right = left;

                leftSum += left * left;
                rightSum += right * right;
                stereoFrames++;

                samples[samplePosition++] = mono;

                if (samplePosition >= FftSize)
                {
                    CalculateFFT();
                    UpdateWaveform();
                    samplePosition = 0;
                }
            }

            if (stereoFrames > 0)
            {
                stereoTargets[0] = Math.Clamp(
                    MathF.Sqrt(leftSum / stereoFrames) * 5f,
                    0, 1);

                stereoTargets[1] = Math.Clamp(
                    MathF.Sqrt(rightSum / stereoFrames) * 5f,
                    0, 1);
            }
        }
    }

    // =====================================================
    // OSCILLOSCOPE DATA
    // =====================================================

    private void UpdateWaveform()
    {
        int start = 0;
        float best = float.MaxValue;

        int searchEnd = FftSize - WavePoints;

        for (int i = 1; i < searchEnd; i++)
        {
            if (samples[i - 1] <= 0 && samples[i] > 0)
            {
                float difference = Math.Abs(samples[i]);

                if (difference < best)
                {
                    best = difference;
                    start = i;
                }
            }
        }

        for (int i = 0; i < WavePoints; i++)
            waveform[i] = samples[start + i];
    }

    // =====================================================
    // FFT
    // =====================================================

    private void CalculateFFT()
{
    Complex[] fft = new Complex[FftSize];

    double windowSum = 0;

    // Hann-fönster
    for (int i = 0; i < FftSize; i++)
    {
        double window =
            0.5 * (1.0 - Math.Cos(
                2.0 * Math.PI * i / (FftSize - 1)));

        fft[i].X = (float)(samples[i] * window);
        fft[i].Y = 0;

        windowSum += window;
    }

    // NAudio FFT
    FastFourierTransform.FFT(true, FftBits, fft);

    float[] spectrum = new float[FftSize / 2];

    // Ensidigt amplitudspektrum
    for (int i = 1; i < spectrum.Length; i++)
    {
        double real = fft[i].X;
        double imag = fft[i].Y;

        double magnitude = Math.Sqrt(
            real * real + imag * imag);

        // NAudio:s FFT använder 1/N-normalisering.
        // Kompensera för den samt Hann-fönstret.
        double amplitude =
            magnitude * FftSize * 2.0 / windowSum;

        spectrum[i] = (float)amplitude;
    }

    const double minFreq = 30.0;

    double maxFreq = Math.Min(
        18000.0,
        sampleRate / 2.0);

    const float minDb = -80f;
    const float maxDb = 0f;

    float bassSum = 0;
    int bassCount = 0;

    for (int band = 0; band < Bands; band++)
    {
        double f1 = minFreq *
            Math.Pow(
                maxFreq / minFreq,
                band / (double)Bands);

        double f2 = minFreq *
            Math.Pow(
                maxFreq / minFreq,
                (band + 1) / (double)Bands);

        int start = Math.Clamp(
            (int)(f1 * FftSize / sampleRate),
            1,
            spectrum.Length - 1);

        int end = Math.Clamp(
            (int)(f2 * FftSize / sampleRate),
            start + 1,
            spectrum.Length);

        double sum = 0;

        for (int i = start; i < end; i++)
            sum += spectrum[i];

        double amplitude = sum / (end - start);

        // dBFS
        double db = 20.0 * Math.Log10(
            Math.Max(amplitude, 1e-12));

        // Fast visningsskala: -80 till 0 dBFS
        targets[band] = Math.Clamp(
            (float)((db - minDb) / (maxDb - minDb)),
            0f,
            1f);

        if (band < 12)
        {
            bassSum += targets[band];
            bassCount++;
        }
    }

    bassLevel = bassCount > 0
        ? bassSum / bassCount
        : 0f;
}

    // =====================================================
    // ANIMATION
    // =====================================================

    private void UpdateAnimation()
{
    lock (audioLock)
    {
        if ((DateTime.UtcNow - lastAudioData).TotalMilliseconds > 200)
        {
            Array.Clear(targets, 0, targets.Length);
            Array.Clear(waveform, 0, waveform.Length);
            Array.Clear(stereoTargets, 0, stereoTargets.Length);

            bassLevel = 0;
        }

        // =====================================================
        // SPECTRUM ANIMATION
        // =====================================================

        for (int i = 0; i < Bands; i++)
        {
            previousLevels[i] = levels[i];

            float target = Math.Clamp(
                targets[i] * sensitivity, 0f, 1f);

            float speed = target > levels[i]
                ? 0.65f
                : 0.18f;

            levels[i] +=
                (target - levels[i]) * speed;

            if (levels[i] >= peaks[i])
            {
                peaks[i] = levels[i];
                peakHold[i] = 18;
            }
            else if (peakHold[i] > 0)
            {
                peakHold[i]--;
            }
            else
            {
                peaks[i] = Math.Max(
                    levels[i],
                    peaks[i] - 0.007f);
            }
        }

        // =====================================================
        // STEREO METERS
        // =====================================================

        for (int ch = 0; ch < 2; ch++)
        {
            float target = Math.Clamp(
                stereoTargets[ch] * sensitivity,
                0f, 1f);

            float speed = target > stereoLevels[ch]
                ? 0.45f
                : 0.10f;

            stereoLevels[ch] +=
                (target - stereoLevels[ch]) * speed;

            if (stereoLevels[ch] >= stereoPeaks[ch])
            {
                stereoPeaks[ch] = stereoLevels[ch];
                stereoPeakHold[ch] = 18;
            }
            else if (stereoPeakHold[ch] > 0)
            {
                stereoPeakHold[ch]--;
            }
            else
            {
                stereoPeaks[ch] = Math.Max(
                    stereoLevels[ch],
                    stereoPeaks[ch] - 0.008f);
            }
        }

        // =====================================================
        // BASS ANIMATION - SEPARATE CALIBRATION
        // =====================================================

        float adjustedBass = Math.Clamp(
            bassLevel * bassSensitivity,
            0f, 1f);

        bassAverage +=
            (adjustedBass - bassAverage) * 0.025f;

        if (adjustedBass > bassEnvelope)
        {
            bassEnvelope +=
                (adjustedBass - bassEnvelope) * 0.75f;
        }
        else
        {
            bassEnvelope *= 0.87f;
        }

        if (beatCooldown > 0)
            beatCooldown--;

        // Justerad beat-detektering
        bool beat =
            adjustedBass > 0.18f &&
            adjustedBass > bassAverage * 1.35f &&
            beatCooldown == 0;

        if (beat)
        {
            beatFlash = 1f;
            beatRing = 0f;
            beatCooldown = 12;
        }

        beatFlash *= 0.84f;

        beatRing = Math.Min(
            1f, beatRing + 0.035f);

        bassPulse = Math.Clamp(
            bassEnvelope * 1.5f +
            beatFlash * 0.5f,
            0f, 1f);

        // =====================================================
        // OSCILLOSCOPE ANIMATION
        // =====================================================

        for (int i = 0; i < WavePoints; i++)
        {
            displayWave[i] +=
                (waveform[i] - displayWave[i]) * 0.65f;
        }
    }
}

    // =====================================================
    // PAINT
    // =====================================================

    protected override void OnPaint(PaintEventArgs e)
    {
        base.OnPaint(e);

        Graphics g = e.Graphics;

        g.SmoothingMode = SmoothingMode.AntiAlias;
        g.CompositingQuality = CompositingQuality.HighSpeed;

        int w = ClientSize.Width;
        int h = ClientSize.Height;

        if (w <= 0 || h <= 0)
            return;

        SpectrumLayout layout = CalculateLayout(w, h);

        DrawBackground(g, w, h);
        DrawGrid(g, w, h);
        DrawBassPulse(g, layout, w, h);
        DrawOscilloscope(g, layout);
        DrawSpectrum(g, layout);
        DrawFrequencyScale(g, layout);
        DrawStereoMeters(g, layout);
        DrawLabels(g, layout);
    }

    private void DrawBackground(Graphics g, int w, int h)
    {
        Color bottom = themeIndex switch
        {
            1 => Color.FromArgb(3, 20, 9),
            2 => Color.FromArgb(25, 12, 3),
            _ => Color.FromArgb(18, 7, 35)
        };

        using var brush = new LinearGradientBrush(
            new Rectangle(0, 0, w, h),
            Color.FromArgb(4, 6, 18),
            bottom,
            LinearGradientMode.Vertical);

        g.FillRectangle(brush, 0, 0, w, h);
    }

    private void DrawGrid(Graphics g, int w, int h)
    {
        using var pen = new Pen(
            Color.FromArgb(20, ThemeColor(0.2f)));

        for (int y = 40; y < h; y += 40)
            g.DrawLine(pen, 0, y, w, y);

        for (int x = 40; x < w; x += 40)
            g.DrawLine(pen, x, 0, x, h);
    }

    // =====================================================
    // STRONG LOCAL BASS EFFECT
    // =====================================================

    private void DrawBassPulse(
        Graphics g,
        SpectrumLayout layout,
        int w,
        int h)
    {
        float pulse = Math.Clamp(bassPulse, 0, 1);

        float cx = layout.BassCenterX;
        float cy = layout.BassCenterY;

        Color color = ThemeColor(0.8f);

        float radius = Math.Min(w, h) *
                       (0.20f + pulse * 0.22f);

        for (int i = 10; i >= 1; i--)
        {
            float r = radius * i / 10f;

            int alpha = Math.Clamp(
                (int)(pulse * 16),
                0, 255);

            using var brush = new SolidBrush(
                Color.FromArgb(alpha, color));

            g.FillEllipse(
                brush,
                cx - r,
                cy - r,
                r * 2,
                r * 2);
        }

        if (beatRing < 1f)
        {
            float eased = 1f -
                MathF.Pow(1f - beatRing, 3);

            float ringRadius =
                Math.Min(w, h) *
                (0.10f + eased * 0.30f);

            float fade = MathF.Pow(
                1f - beatRing, 2);

            int alpha = Math.Clamp(
                (int)(fade * 230), 0, 255);

            using var ringPen = new Pen(
                Color.FromArgb(alpha, color),
                (3f + beatFlash * 5f) * layout.Scale);

            g.DrawEllipse(
                ringPen,
                cx - ringRadius,
                cy - ringRadius,
                ringRadius * 2,
                ringRadius * 2);
        }
    }

    // =====================================================
    // OSCILLOSCOPE
    // =====================================================

    private void DrawOscilloscope(Graphics g, SpectrumLayout layout)
    {
        RectangleF area = layout.Oscilloscope;

        float centerY = area.Y + area.Height / 2f;

        // 1.0 motsvarar full digital amplitud (0 dBFS)
        float amplitude = area.Height * 0.5f;

        PointF[] points = new PointF[WavePoints];

        for (int i = 0; i < WavePoints; i++)
        {
            float x = area.X +
                i / (float)(WavePoints - 1) * area.Width;

            float gain = 6.0f * sensitivity;

            float sample = MathF.Tanh(displayWave[i] * gain);

            float y = centerY - sample * amplitude;

            points[i] = new PointF(x, y);
        }

        Color color = ThemeColor(0.15f);

        // Begränsa ritningen till oscilloskopets område
        GraphicsState state = g.Save();

        g.SetClip(area);

        using (var glow = new Pen(
            Color.FromArgb(35, color),
            Math.Max(3f, 10f * layout.Scale)))
        {
            glow.LineJoin = LineJoin.Round;
            g.DrawLines(glow, points);
        }

        using (var line = new Pen(
            Color.FromArgb(230, color),
            Math.Max(1f, 2f * layout.Scale)))
        {
            line.LineJoin = LineJoin.Round;
            g.DrawLines(line, points);
        }

        g.Restore(state);
}

    // =====================================================
    // SPECTRUM
    // =====================================================

    private void DrawSpectrum(Graphics g, SpectrumLayout layout)
    {
        RectangleF area = layout.Spectrum;

        float bandWidth = area.Width / Bands;
        float gap = Math.Max(
            1f, bandWidth * 0.18f);

        float centerY = layout.SpectrumBaseline;
        float maxHeight = layout.SpectrumHeight;

        using var baselinePen = new Pen(
            Color.FromArgb(100, ThemeColor(0.1f)), 1);

        g.DrawLine(
            baselinePen,
            area.Left,
            centerY,
            area.Right,
            centerY);

        for (int i = 0; i < Bands; i++)
        {
            float x = area.Left + i * bandWidth;
            float barWidth = Math.Max(
                1f, bandWidth - gap);

            float level = levels[i];
            float barHeight = level * maxHeight;

            Color color = ThemeColor(
                i / (float)Bands);

            float trailHeight =
                Math.Max(previousLevels[i], level) *
                maxHeight;

            if (trailHeight > barHeight + 1)
            {
                using var trailBrush = new SolidBrush(
                    Color.FromArgb(35, color));

                g.FillRectangle(
                    trailBrush,
                    x,
                    centerY - trailHeight,
                    barWidth,
                    trailHeight);
            }

            if (barHeight < 1)
                continue;

            RectangleF rect = new RectangleF(
                x,
                centerY - barHeight,
                barWidth,
                barHeight);

            float glowSize = Math.Max(
                1f, 4f * layout.Scale);

            using (var outerGlow = new SolidBrush(
                Color.FromArgb(18, color)))
            {
                g.FillRectangle(
                    outerGlow,
                    x - glowSize,
                    centerY - barHeight - glowSize,
                    barWidth + glowSize * 2,
                    barHeight + glowSize * 2);
            }

            using (var innerGlow = new SolidBrush(
                Color.FromArgb(45, color)))
            {
                g.FillRectangle(
                    innerGlow,
                    x - 1,
                    centerY - barHeight - 1,
                    barWidth + 2,
                    barHeight + 2);
            }

            using (var brush = new LinearGradientBrush(
                rect,
                Color.FromArgb(255, color),
                Color.FromArgb(100, color),
                LinearGradientMode.Vertical))
            {
                g.FillRectangle(brush, rect);
            }

            using (var topBrush = new SolidBrush(
                Color.FromArgb(220, 230, 250, 255)))
            {
                g.FillRectangle(
                    topBrush,
                    x,
                    centerY - barHeight,
                    barWidth,
                    Math.Max(1f, 2f * layout.Scale));
            }

            float peakY =
                centerY - peaks[i] * maxHeight;

            using (var peakGlow = new SolidBrush(
                Color.FromArgb(60, color)))
            {
                g.FillRectangle(
                    peakGlow,
                    x - 1,
                    peakY - 3,
                    barWidth + 2,
                    5);
            }

            using (var peakBrush = new SolidBrush(
                Color.FromArgb(240, 235, 250, 255)))
            {
                g.FillRectangle(
                    peakBrush,
                    x,
                    peakY - 2,
                    barWidth,
                    2);
            }

            float reflectionHeight = Math.Min(
                barHeight * 0.15f,
                layout.SpectrumHeight * 0.10f);

            if (reflectionHeight > 1)
            {
                RectangleF reflection = new RectangleF(
                    x,
                    centerY + 2,
                    barWidth,
                    reflectionHeight);

                using var reflectionBrush =
                    new LinearGradientBrush(
                        reflection,
                        Color.FromArgb(50, color),
                        Color.FromArgb(0, color),
                        LinearGradientMode.Vertical);

                g.FillRectangle(
                    reflectionBrush,
                    reflection);
            }
        }
    }

    // =====================================================
    // FREQUENCY SCALE
    // =====================================================

    private void DrawFrequencyScale(Graphics g, SpectrumLayout layout)
    {
        float margin = layout.Margin;
        float width = layout.Spectrum.Width;
        float y = layout.FrequencyY;

        double minFreq = 30;
        double maxFreq = Math.Min(18000, sampleRate / 2.0);

        int[] frequencies =
        {
            50, 100, 500, 1000, 5000, 10000
        };

        using var font = new Font(
            "Consolas",
            Math.Max(6f, 8f * layout.Scale),
            FontStyle.Regular);

        using var brush = new SolidBrush(
            Color.FromArgb(130, 170, 190, 210));

        using var pen = new Pen(
            Color.FromArgb(80, ThemeColor(0.3f)));

        foreach (int frequency in frequencies)
        {
            if (frequency >= maxFreq)
                continue;

            double position =
                Math.Log(frequency / minFreq) /
                Math.Log(maxFreq / minFreq);

            float x = margin + (float)position * width;

            g.DrawLine(
                pen,
                x, y - 5 * layout.Scale,
                x, y);

            string label = frequency >= 1000
                ? $"{frequency / 1000}k"
                : frequency.ToString();

            SizeF size = g.MeasureString(label, font);

            g.DrawString(
                label,
                font,
                brush,
                x - size.Width / 2,
                y);
        }
    }

    // =====================================================
    // MIRRORED STEREO METERS
    // =====================================================

    private void DrawStereoMeters(Graphics g, SpectrumLayout layout)
    {
        float centerX =
            layout.Spectrum.Left +
            layout.Spectrum.Width / 2f;

        float y = layout.StereoY;

        float meterWidth = Math.Min(
            layout.Spectrum.Width * 0.28f,
            290f * layout.Scale);

        float meterHeight = Math.Max(
            3f, 7f * layout.Scale);

        float centerGap = Math.Max(
            12f, 24f * layout.Scale);

        Color color = ThemeColor(0.35f);

        using var font = new Font(
            "Consolas",
            Math.Max(7f, 9f * layout.Scale),
            FontStyle.Bold);

        using var labelBrush = new SolidBrush(
            Color.FromArgb(150, 190, 210, 230));

        using (var centerPen = new Pen(
            Color.FromArgb(90, color), 1))
        {
            g.DrawLine(
                centerPen,
                centerX,
                y - 6 * layout.Scale,
                centerX,
                y + meterHeight + 6 * layout.Scale);
        }

        for (int ch = 0; ch < 2; ch++)
        {
            bool left = ch == 0;

            float x = left
                ? centerX - centerGap / 2f - meterWidth
                : centerX + centerGap / 2f;

            string label = left ? "L" : "R";

            float labelX = left
                ? centerX - centerGap / 2f - 13 * layout.Scale
                : centerX + centerGap / 2f + 3 * layout.Scale;

            g.DrawString(
                label,
                font,
                labelBrush,
                labelX,
                y - 18 * layout.Scale);

            using (var background = new SolidBrush(
                Color.FromArgb(65, 30, 40, 55)))
            {
                g.FillRectangle(
                    background,
                    x, y,
                    meterWidth, meterHeight);
            }

            float levelWidth =
                stereoLevels[ch] * meterWidth;

            float fillX = left
                ? x + meterWidth - levelWidth
                : x;

            if (levelWidth > 1)
            {
                using var glow = new SolidBrush(
                    Color.FromArgb(35, color));

                g.FillRectangle(
                    glow,
                    fillX - 1,
                    y - 1,
                    levelWidth + 2,
                    meterHeight + 2);
            }

            using (var brush = new SolidBrush(
                Color.FromArgb(210, color)))
            {
                g.FillRectangle(
                    brush,
                    fillX,
                    y,
                    levelWidth,
                    meterHeight);
            }

            float peakX = left
                ? x + meterWidth -
                  stereoPeaks[ch] * meterWidth
                : x + stereoPeaks[ch] * meterWidth;

            using (var peakBrush = new SolidBrush(
                Color.FromArgb(220, 230, 245, 255)))
            {
                g.FillRectangle(
                    peakBrush,
                    peakX - 1,
                    y - 1,
                    2,
                    meterHeight + 2);
            }
        }
    }

    // =====================================================
    // LABELS
    // =====================================================

    private void DrawLabels(Graphics g, SpectrumLayout layout)
    {
        float titleSize = Math.Max(
            12f, 19f * layout.Scale);

        float smallSize = Math.Max(
            7f, 10f * layout.Scale);

        using var titleFont = new Font(
            "Consolas",
            titleSize,
            FontStyle.Bold);

        using var smallFont = new Font(
            "Consolas",
            smallSize,
            FontStyle.Regular);

        using var titleBrush = new SolidBrush(
            Color.FromArgb(180, 220, 255));

        using var infoBrush = new SolidBrush(
            Color.FromArgb(110, 160, 200));

        float x = layout.Margin;

        g.DrawString(
            "SPECTRUM",
            titleFont,
            titleBrush,
            x,
            layout.HeaderY);

        g.DrawString(
            "64 BAND / FFT 2048 / SYSTEM AUDIO",
            smallFont,
            infoBrush,
            x,
            layout.HeaderY + 32 * layout.Scale);

        string status =
            $"THEME: {themeNames[themeIndex]}   " +
            $"GAIN: {sensitivity:0.0}x";

        g.DrawString(
            status,
            smallFont,
            infoBrush,
            x,
            layout.StatusY);

        g.DrawString(
            "F11 FULLSCREEN | C THEME | +/- GAIN | ESC EXIT",
            smallFont,
            infoBrush,
            x,
            layout.HelpY);
    }

    // =====================================================
    // COLOR THEMES
    // =====================================================

    private Color ThemeColor(float t)
    {
        t = Math.Clamp(t, 0, 1);

        switch (themeIndex)
        {
            case 1:
                return Color.FromArgb(
                    (int)(20 + t * 80),
                    255,
                    (int)(70 + t * 80));

            case 2:
                return Color.FromArgb(
                    255,
                    (int)(190 - t * 90),
                    (int)(30 + t * 20));

            default:
                if (t < 0.5f)
                {
                    float k = t * 2;

                    return Color.FromArgb(
                        (int)(220 * k),
                        (int)(230 - 170 * k),
                        255);
                }

                float p = (t - 0.5f) * 2;

                return Color.FromArgb(
                    220 + (int)(35 * p),
                    (int)(60 + 30 * p),
                    255 - (int)(120 * p));
        }
    }

    // =====================================================
    // KEYBOARD
    // =====================================================

    private void OnKeyDown(object? sender, KeyEventArgs e)
    {
        if (e.KeyCode == Keys.F11)
        {
            ToggleFullscreen();
        }
        else if (e.KeyCode == Keys.Escape)
        {
            Close();
        }
        else if (e.KeyCode == Keys.C)
        {
            themeIndex = (themeIndex + 1) % 3;
        }
        else if (e.KeyCode == Keys.Add ||
                 e.KeyCode == Keys.Oemplus)
        {
            sensitivity = Math.Min(
                5f, sensitivity + 0.1f);
        }
        else if (e.KeyCode == Keys.Subtract ||
                 e.KeyCode == Keys.OemMinus)
        {
            sensitivity = Math.Max(
                0.1f, sensitivity - 0.1f);
        }

        e.Handled = true;
    }

    private void ToggleFullscreen()
    {
        if (!fullscreen)
        {
            oldBounds = Bounds;
            oldBorder = FormBorderStyle;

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