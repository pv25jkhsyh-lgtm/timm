/* ------------------------------------------------------------------
   Картинка собирается из искр -> контур -> цветная заливка -> блик -> цитата.
   Порт анимации с видео (pygame) на canvas. Кнопка: собрать / исчезнуть.

   Вся анимация - чистая функция от времени t, поэтому "исчезнуть"
   - это просто проигрывание той же анимации назад (в 3 раза быстрее).
------------------------------------------------------------------- */
(() => {
  'use strict';

  /* ================= НАСТРОЙКИ (те же имена, что в коде на видео) ================= */
  const CFG = {
    QUOTE: 'Даже сталь\nпомнит тепло твоих рук.',
    FOCUS_REL: [0.46, 0.27],      // откуда расходятся искры (доля ширины/высоты)

    TRACE_START: 0.2,             // когда начинают рисоваться контуры
    TRACE_SPREAD: 4.2,            // за сколько секунд контур расходится от фокуса
    SEG_LEN: 140,                 // макс. длина одного отрезка контура
    SEG_SPEED: 60,                // скорость рисования отрезка (px/с)
    SEG_MIN_DUR: 1.2,
    SEG_MAX_DUR: 2.4,
    SPARK_FLY: 0.35,              // искра проявляется на месте за столько секунд до начала линии

    FILL_START: 7.0,              // начало цветной заливки
    FILL_END: 13.0,
    SHIMMER_START: 13.4,          // блик, пробегающий по картинке
    SHIMMER_DUR: 2.4,
    TEXT_START: 14.6,             // цитата по словам
    WORD_GAP: 0.35,
    WORD_DUR: 1.6,
    TWINKLES: 45,                 // мерцающие звёздочки

    UNDO_SPEED: 3,                // во сколько раз быстрее "исчезает", чем собирается

    // цвета заливки сверху вниз (как STOPS на видео)
    STOPS: [[255, 215, 140], [120, 230, 200], [90, 175, 240], [190, 150, 255]],
    INK: [6, 8, 22],              // цвет линий рисунка после заливки

    WORK_MAX: 900,                // размер, в котором считаются контуры/заливка
    EDGE_STRONG: 0.62,            // перцентиль "сильного" края (больше -> меньше линий)
    MAX_POINTS: 60000             // потолок точек контура (для скорости)
  };

  /* ================= помощники ================= */
  const clamp = (x, a = 0, b = 1) => (x < a ? a : x > b ? b : x);
  const lerp = (a, b, k) => a + (b - a) * k;
  const smooth = (a, b, x) => { x = clamp((x - a) / (b - a)); return x * x * (3 - 2 * x); };
  const easeInOut = x => (x < .5 ? 4 * x * x * x : 1 - Math.pow(-2 * x + 2, 3) / 2);
  const easeSine = x => -(Math.cos(Math.PI * x) - 1) / 2;
  const easeOut = x => 1 - Math.pow(1 - x, 3);
  function mulberry32(a) {
    return () => {
      a |= 0; a = (a + 0x6D2B79F5) | 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }
  const rand = mulberry32(7);

  function palette(g) {
    const S = CFG.STOPS;
    g = clamp(g) * (S.length - 1);
    const i = Math.min(g | 0, S.length - 2), f = g - i;
    return [lerp(S[i][0], S[i + 1][0], f), lerp(S[i][1], S[i + 1][1], f), lerp(S[i][2], S[i + 1][2], f)];
  }

  /* ================= DOM ================= */
  const canvas = document.getElementById('stage');
  const ctx = canvas.getContext('2d');
  const btn = document.getElementById('toggle');
  const label = btn.querySelector('.label');

  /* ================= состояние ================= */
  let W = 0, H = 0;                // размер рабочего изображения
  let ready = false;
  let segs = [];                   // отрезки контура
  let glints = [];                 // блестящие точки на линиях
  let buckets = [];                // кэш-слои готовых отрезков контура
  let allCv = null, allEnd = 0;    // все отрезки одним слоем

    // блестящие точки на линиях
  let dust = [];                   // медленные пылинки в воздухе
  let stars = [];                  // мерцающие звёздочки
  let fullCanvas;                  // готовая цветная картинка
  let focus = [0, 0];

  let VW = 0, VH = 0, DPR = 1;
  let OX = 0, OY = 0, DW = 0, DH = 0, S = 1;  // где и как рисуется картинка
  let textLayout = [];
  let fontPx = 24, textY = 0;

  // слова цитаты
  const lines = CFG.QUOTE.split('\n').map(l => l.trim().split(/\s+/));
  const nWords = lines.reduce((n, l) => n + l.length, 0);
  const END_T = CFG.TEXT_START + (nWords - 1) * CFG.WORD_GAP + CFG.WORD_DUR + 0.6;

  let t = 0;          // текущее время анимации
  let dir = 0;        // +1 собирается, -1 исчезает, 0 стоит

  /* ================= анализ картинки ================= */
  function analyse(img) {
    const k = Math.min(1, CFG.WORK_MAX / Math.max(img.naturalWidth, img.naturalHeight));
    W = Math.round(img.naturalWidth * k);
    H = Math.round(img.naturalHeight * k);
    const N = W * H;

    const c = document.createElement('canvas');
    c.width = W; c.height = H;
    const cx = c.getContext('2d', { willReadFrequently: true });
    cx.drawImage(img, 0, 0, W, H);
    const px = cx.getImageData(0, 0, W, H).data;

    // яркость + растяжка контраста (2%..98%)
    let lum = new Float32Array(N);
    const hist = new Uint32Array(256);
    for (let i = 0; i < N; i++) {
      const v = 0.299 * px[i * 4] + 0.587 * px[i * 4 + 1] + 0.114 * px[i * 4 + 2];
      lum[i] = v / 255; hist[v | 0]++;
    }
    let acc = 0, lo = 0, hi = 255;
    for (let i = 0; i < 256; i++) { acc += hist[i]; if (acc >= N * 0.02) { lo = i; break; } }
    acc = 0;
    for (let i = 255; i >= 0; i--) { acc += hist[i]; if (acc >= N * 0.02) { hi = i; break; } }
    const span = Math.max(20, hi - lo);
    for (let i = 0; i < N; i++) lum[i] = clamp((lum[i] * 255 - lo) / span);

    buildFillMaps(lum);
    buildEdges(lum);
  }

  /* ---------- заливка ----------
     Полноразмерная цветная картинка готовится один раз (fullCanvas).
     Каждый кадр считается только маленькая карта "где проявилось" (1/4 размера),
     она растягивается и накладывается через canvas-композитинг. */
  const LOW = 4;
  const BAND = 0.28;
  let lw = 0, lh = 0, ldist, lproj, lpaper, maskCv, maskCtx, maskImg, lightCv, lightCtx, lightImg, revealCv, revealCtx;

  function buildFillMaps(lum) {
    const N = W * H;
    focus = [CFG.FOCUS_REL[0] * W, CFG.FOCUS_REL[1] * H];
    const maxD = Math.max(
      Math.hypot(focus[0], focus[1]), Math.hypot(W - focus[0], focus[1]),
      Math.hypot(focus[0], H - focus[1]), Math.hypot(W - focus[0], H - focus[1])
    );
    const fe = Math.min(W, H) * 0.07;           // мягкий край картинки
    const ink = CFG.INK;

    fullCanvas = document.createElement('canvas');
    fullCanvas.width = W; fullCanvas.height = H;
    const fctx = fullCanvas.getContext('2d');
    const img = fctx.createImageData(W, H), out = img.data;
    const paper = new Float32Array(N);

    for (let y = 0; y < H; y++) {
      const ny = y / (H - 1);
      for (let x = 0; x < W; x++) {
        const i = y * W + x, nx = x / (W - 1), o = i * 4;
        const v = Math.pow(smooth(0.10, 0.82, lum[i]), 1.15);   // 0 = чернила, 1 = бумага
        paper[i] = v;
        const pal = palette(ny * 0.72 + nx * 0.28);
        out[o]     = lerp(ink[0], pal[0] * 0.95, v);
        out[o + 1] = lerp(ink[1], pal[1] * 0.95, v);
        out[o + 2] = lerp(ink[2], pal[2] * 0.95, v);
        out[o + 3] = smooth(0, fe, Math.min(x, W - 1 - x, y, H - 1 - y)) * 255;
      }
    }
    fctx.putImageData(img, 0, 0);

    // маленькие карты для анимации проявления
    lw = Math.ceil(W / LOW); lh = Math.ceil(H / LOW);
    ldist = new Float32Array(lw * lh);
    lproj = new Float32Array(lw * lh);
    lpaper = new Float32Array(lw * lh);
    for (let y = 0; y < lh; y++) {
      for (let x = 0; x < lw; x++) {
        const cx = Math.min(W - 1, x * LOW + LOW / 2), cy = Math.min(H - 1, y * LOW + LOW / 2);
        const j = y * lw + x;
        ldist[j] = Math.hypot(cx - focus[0], cy - focus[1]) / maxD;
        lproj[j] = (cy / (H - 1)) * 0.85 + (cx / (W - 1)) * 0.25;
        let sum = 0, cnt = 0;                      // средняя "светлота бумаги" блока
        for (let yy = y * LOW; yy < Math.min(H, y * LOW + LOW); yy++)
          for (let xx = x * LOW; xx < Math.min(W, x * LOW + LOW); xx++) { sum += paper[yy * W + xx]; cnt++; }
        lpaper[j] = sum / cnt;
      }
    }
    const mk = () => {
      const c = document.createElement('canvas'); c.width = lw; c.height = lh;
      const x = c.getContext('2d'); const im = x.createImageData(lw, lh);
      for (let i = 0; i < lw * lh; i++) { im.data[i * 4] = im.data[i * 4 + 1] = im.data[i * 4 + 2] = 255; }
      return [c, x, im];
    };
    [maskCv, maskCtx, maskImg] = mk();
    [lightCv, lightCtx, lightImg] = mk();
    revealCv = document.createElement('canvas');
    revealCv.width = W; revealCv.height = H;
    revealCtx = revealCv.getContext('2d');
  }

  // собирает на revealCv частично проявленную картинку (p = 0..1) с бликом
  function paintReveal(p, shimS, shimOn) {
    const n = lw * lh, m = maskImg.data, l = lightImg.data;
    const w = p * (1 + BAND), invB = 1 / BAND, invSW = 1 / 0.085, glowOn = p < 1 ? 1 : 0;
    for (let i = 0; i < n; i++) {
      let a = (w - ldist[i]) * invB;
      a = a <= 0 ? 0 : a >= 1 ? 1 : a * a * (3 - 2 * a);
      m[i * 4 + 3] = a * 255;
      let add = glowOn * 4 * a * (1 - a) * 0.30;                 // светящийся фронт
      if (shimOn) {
        const x = (lproj[i] - shimS) * invSW;
        if (x > -3 && x < 3) add += Math.exp(-x * x) * 0.62;     // блик
      }
      l[i * 4 + 3] = Math.min(1, add * lpaper[i]) * 255;
    }
    maskCtx.putImageData(maskImg, 0, 0);
    lightCtx.putImageData(lightImg, 0, 0);

    const c = revealCtx;
    c.imageSmoothingEnabled = true;
    c.globalCompositeOperation = 'source-over';
    c.clearRect(0, 0, W, H);
    c.drawImage(maskCv, 0, 0, W, H);          // альфа = где проявилось
    c.globalCompositeOperation = 'source-in';
    c.drawImage(fullCanvas, 0, 0);            // цвет из готовой заливки
    c.globalCompositeOperation = 'source-atop';
    c.drawImage(lightCv, 0, 0, W, H);         // белый свет только поверх проявленного
    c.globalCompositeOperation = 'source-over';
  }

  /* ---------- контуры: Собель -> подавление не-максимумов -> гистерезис -> цепочки ---------- */
  function blur3(src) {
    const dst = new Float32Array(src.length);
    for (let y = 1; y < H - 1; y++) {
      for (let x = 1; x < W - 1; x++) {
        const i = y * W + x;
        dst[i] = (src[i - W - 1] + 2 * src[i - W] + src[i - W + 1] +
                  2 * src[i - 1] + 4 * src[i] + 2 * src[i + 1] +
                  src[i + W - 1] + 2 * src[i + W] + src[i + W + 1]) / 16;
      }
    }
    return dst;
  }

  function boxBlur(src, r) {
    const tmp = new Float32Array(src.length), dst = new Float32Array(src.length);
    for (let y = 0; y < H; y++) {            // по горизонтали (бегущая сумма)
      let sum = 0;
      for (let x = -r; x <= r; x++) sum += src[y * W + clamp(x, 0, W - 1)];
      for (let x = 0; x < W; x++) {
        tmp[y * W + x] = sum / (2 * r + 1);
        sum += src[y * W + Math.min(W - 1, x + r + 1)] - src[y * W + Math.max(0, x - r)];
      }
    }
    for (let x = 0; x < W; x++) {            // по вертикали
      let sum = 0;
      for (let y = -r; y <= r; y++) sum += tmp[clamp(y, 0, H - 1) * W + x];
      for (let y = 0; y < H; y++) {
        dst[y * W + x] = sum / (2 * r + 1);
        sum += tmp[Math.min(H - 1, y + r + 1) * W + x] - tmp[Math.max(0, y - r) * W + x];
      }
    }
    return dst;
  }

  function buildEdges(lum) {
    const N = W * H;
    const g = blur3(blur3(lum));
    const mag = new Float32Array(N), q = new Uint8Array(N);

    for (let y = 1; y < H - 1; y++) {
      for (let x = 1; x < W - 1; x++) {
        const i = y * W + x;
        const a = g[i - W - 1], b = g[i - W], c = g[i - W + 1];
        const d = g[i - 1], f = g[i + 1];
        const gg = g[i + W - 1], h = g[i + W], ii = g[i + W + 1];
        const gx = (c + 2 * f + ii) - (a + 2 * d + gg);
        const gy = (gg + 2 * h + ii) - (a + 2 * b + c);
        mag[i] = Math.hypot(gx, gy);
        let deg = Math.atan2(gy, gx) * 57.29578 + 180; if (deg >= 180) deg -= 180;
        q[i] = deg < 22.5 || deg >= 157.5 ? 0 : deg < 67.5 ? 1 : deg < 112.5 ? 2 : 3;
      }
    }

    // локальная нормализация: тонкие линии лиц не должны тонуть в густой штриховке
    const avg = boxBlur(boxBlur(mag, Math.round(Math.min(W, H) * 0.035)), Math.round(Math.min(W, H) * 0.035));
    const mean = mag.reduce((a, b) => a + b, 0) / N || 1;
    for (let i = 0; i < N; i++) mag[i] = mag[i] / Math.pow(avg[i] + mean * 0.6, 0.75);

    const nms = new Float32Array(N);
    const nz = [];
    for (let y = 2; y < H - 2; y++) {
      for (let x = 2; x < W - 2; x++) {
        const i = y * W + x, m = mag[i];
        let n1, n2;
        switch (q[i]) {
          case 0: n1 = mag[i - 1]; n2 = mag[i + 1]; break;
          case 1: n1 = mag[i - W - 1]; n2 = mag[i + W + 1]; break;
          case 2: n1 = mag[i - W]; n2 = mag[i + W]; break;
          default: n1 = mag[i - W + 1]; n2 = mag[i + W - 1];
        }
        if (m >= n1 && m >= n2 && m > 1e-4) { nms[i] = m; nz.push(m); }
      }
    }
    nz.sort((p, r) => p - r);
    let hiT = nz[Math.floor(nz.length * CFG.EDGE_STRONG)] || 0.2;

    // гистерезис с авто-подбором, чтобы не превысить бюджет точек
    let edge;
    for (let tries = 0; tries < 6; tries++) {
      edge = hysteresis(nms, hiT, hiT * 0.45);
      let cnt = 0; for (let i = 0; i < N; i++) cnt += edge[i];
      if (cnt <= CFG.MAX_POINTS * 1.4) break;
      hiT *= 1.25;
    }
    buildSegments(edge);
  }

  function hysteresis(nms, hi, lo) {
    const N = W * H, out = new Uint8Array(N), stack = [];
    for (let i = 0; i < N; i++) if (nms[i] >= hi) { out[i] = 1; stack.push(i); }
    while (stack.length) {
      const i = stack.pop();
      for (let dy = -1; dy <= 1; dy++) {
        for (let dx = -1; dx <= 1; dx++) {
          const j = i + dy * W + dx;
          if (j > 0 && j < N && !out[j] && nms[j] >= lo) { out[j] = 1; stack.push(j); }
        }
      }
    }
    return out;
  }

  const NB = [[1, 0], [1, 1], [0, 1], [-1, 1], [-1, 0], [-1, -1], [0, -1], [1, -1]];

  function buildSegments(edge) {
    const N = W * H, visited = new Uint8Array(N);
    const deg = i => {
      const x = i % W, y = (i / W) | 0; let n = 0;
      for (const [dx, dy] of NB) {
        const nx = x + dx, ny = y + dy;
        if (nx >= 0 && ny >= 0 && nx < W && ny < H && edge[ny * W + nx]) n++;
      }
      return n;
    };

    const chains = [];
    const walk = start => {
      const pts = [start]; visited[start] = 1;
      let cur = start, pd = -1;
      for (;;) {
        const cx = cur % W, cy = (cur / W) | 0;
        let bi = -1, bd = -1, bs = 99;
        for (let d = 0; d < 8; d++) {
          const nx = cx + NB[d][0], ny = cy + NB[d][1];
          if (nx < 0 || ny < 0 || nx >= W || ny >= H) continue;
          const ni = ny * W + nx;
          if (!edge[ni] || visited[ni]) continue;
          let s = 0;
          if (pd >= 0) { const df = Math.abs(d - pd); s = Math.min(df, 8 - df); }
          if (d & 1) s += 0.25;
          if (s < bs) { bs = s; bi = ni; bd = d; }
        }
        if (bi < 0) break;
        visited[bi] = 1; pts.push(bi); cur = bi; pd = bd;
      }
      return pts;
    };

    const seeds = [];
    for (let i = 0; i < N; i++) if (edge[i] && deg(i) <= 1) seeds.push(i);
    for (const i of seeds) if (!visited[i]) chains.push(walk(i));
    for (let i = 0; i < N; i++) if (edge[i] && !visited[i]) chains.push(walk(i));

    // режем на отрезки и назначаем время
    const k2 = H / 800;
    const segLen = Math.max(30, Math.round(CFG.SEG_LEN * k2));
    const speed = CFG.SEG_SPEED * k2;
    const maxD = Math.hypot(Math.max(focus[0], W - focus[0]), Math.max(focus[1], H - focus[1]));

    let all = [];
    for (const ch of chains) {
      if (ch.length < 10) continue;
      for (let s = 0; s < ch.length; s += segLen) {
        const part = ch.slice(s, Math.min(ch.length, s + segLen + 1));
        if (part.length < 8) continue;
        all.push(part);
      }
    }
    // если точек слишком много - оставляем самые длинные
    let total = all.reduce((n, p) => n + p.length, 0);
    if (total > CFG.MAX_POINTS) {
      all.sort((a, b) => b.length - a.length);
      let sum = 0, keep = 0;
      while (keep < all.length && sum + all[keep].length <= CFG.MAX_POINTS) sum += all[keep++].length;
      all = all.slice(0, keep);
    }

    segs = all.map(part => {
      // берём каждую 2-ю точку: линия выглядит так же, а рисовать вдвое дешевле
      const pts = part.filter((_, j) => j % 2 === 0 || j === part.length - 1);
      const n = pts.length, xy = new Float32Array(n * 2);
      for (let j = 0; j < n; j++) { xy[j * 2] = pts[j] % W + 0.5; xy[j * 2 + 1] = ((pts[j] / W) | 0) + 0.5; }
      const d = Math.hypot(xy[0] - focus[0], xy[1] - focus[1]) / maxD;
      const ts = CFG.TRACE_START + CFG.TRACE_SPREAD * Math.pow(d, 0.9) + rand() * 0.7;
      const dur = clamp(part.length / speed, CFG.SEG_MIN_DUR, CFG.SEG_MAX_DUR);
      const ang = rand() * Math.PI * 2, rad = (60 + rand() * 170) * k2;
      return { xy, n, ts, dur, sx: xy[0] + Math.cos(ang) * rad, sy: xy[1] + Math.sin(ang) * rad };
    });

    segs.sort((a, b) => (a.ts + a.dur) - (b.ts + b.dur));   // по времени завершения

    // блестящие точки на линиях
    glints = [];
    for (let i = 0; i < Math.min(150, segs.length); i++) {
      const sg = segs[(rand() * segs.length) | 0];
      glints.push({ sg, idx: (rand() * sg.n) | 0, ph: rand() * 6.28, sp: 1.2 + rand() * 2.2 });
    }
    dust = [];
    for (let i = 0; i < 70; i++) dust.push({ x: rand(), y: rand(), v: 0.006 + rand() * 0.014, ph: rand() * 6.28, r: 0.7 + rand() * 1.1, sw: 6 + rand() * 14 });
    // звёздочки по экрану (в долях вьюпорта)
    stars = [];
    for (let i = 0; i < CFG.TWINKLES; i++) {
      stars.push({ x: rand(), y: rand() * 0.92, ph: rand() * 6.28, sp: 1.2 + rand() * 2.4, r: 0.5 + rand() * 0.9, d: rand() });
    }
  }

  /* ================= размеры и раскладка ================= */
  function resize() {
    DPR = Math.min(window.devicePixelRatio || 1, 2);
    VW = window.innerWidth; VH = window.innerHeight;
    canvas.width = Math.round(VW * DPR);
    canvas.height = Math.round(VH * DPR);
    if (!ready) return;

    S = Math.min((VW * 0.94) / W, (VH * 0.70) / H);
    DW = W * S; DH = H * S;
    OX = (VW - DW) / 2;
    OY = Math.max(10, (VH - DH - 150) / 2);
    buildBuckets();

    // раскладка цитаты
    fontPx = clamp(VW * 0.058, 19, 34);
    ctx.font = `italic 500 ${fontPx}px "Cormorant Garamond", Georgia, serif`;
    const gap = ctx.measureText(' ').width;
    textLayout = [];
    let k = 0;
    const lh = fontPx * 1.32;
    textY = Math.min(OY + DH + fontPx * 1.5, VH - 120 - lh * (lines.length - 1));
    lines.forEach((words, li) => {
      const widths = words.map(w => ctx.measureText(w).width);
      const total = widths.reduce((a, b) => a + b, 0) + gap * (words.length - 1);
      let x = VW / 2 - total / 2;
      words.forEach((w, wi) => {
        textLayout.push({ w, x, y: textY + li * lh, k: k++ });
        x += widths[wi] + gap;
      });
    });
  }

  /* ================= отрисовка ================= */
  function render(now) {
    ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
    ctx.clearRect(0, 0, VW, VH);
    if (!ready) return;

    const fillP = easeInOut(clamp((t - CFG.FILL_START) / (CFG.FILL_END - CFG.FILL_START)));

    // мягкое свечение за картинкой
    if (fillP > 0) {
      const cx = OX + DW / 2, cy = OY + DH * 0.45;
      const gr = ctx.createRadialGradient(cx, cy, 0, cx, cy, DH * 0.75);
      gr.addColorStop(0, `rgba(80,200,210,${0.16 * fillP})`);
      gr.addColorStop(1, 'rgba(80,200,210,0)');
      ctx.fillStyle = gr;
      ctx.fillRect(0, 0, VW, VH);
    }

    // лёгкий "наезд камеры": в начале чуть ближе, к концу садится на место
    const z = 1 + 0.045 * (1 - easeOut(clamp(t / END_T)));
    const cx0 = VW / 2, cy0 = OY + DH / 2;
    ctx.save();
    ctx.translate(cx0, cy0); ctx.scale(z, z); ctx.translate(-cx0, -cy0);
    drawOutlines(now, fillP);
    drawFill(fillP);
    ctx.restore();

    drawStars(now);
    drawVignette();
    drawText();
  }

  /* Контуры: готовые отрезки лежат в слоях-кэшах (по времени завершения),
     поэтому каждый кадр рисуются только те отрезки, что ещё в процессе. */
  const BUCKETS = 12;

  function strokeSegs(c, lists, tNow, a) {
    c.beginPath();
    for (const list of lists) {
      for (const sg of list) {
        if (tNow <= sg.ts) continue;
        const f = easeSine(clamp((tNow - sg.ts) / sg.dur));
        const m = Math.max(2, Math.floor(f * sg.n)), xy = sg.xy;
        c.moveTo(xy[0], xy[1]);
        for (let j = 1; j < m; j++) c.lineTo(xy[j * 2], xy[j * 2 + 1]);
      }
    }
    c.strokeStyle = `rgba(110,190,255,${0.22 * a})`;
    c.lineWidth = 3.2 / S;
    c.stroke();
    c.strokeStyle = `rgba(222,244,248,${0.92 * a})`;
    c.lineWidth = 1.05 / S;
    c.stroke();
  }

  function buildBuckets() {
    buckets = [];
    if (!segs.length) return;
    const per = Math.ceil(segs.length / BUCKETS);
    for (let i = 0; i < segs.length; i += per) {
      const list = segs.slice(i, i + per);
      const cv = document.createElement('canvas');
      cv.width = Math.round(DW * DPR); cv.height = Math.round(DH * DPR);
      const c = cv.getContext('2d');
      c.setTransform(cv.width / W, 0, 0, cv.height / H, 0, 0);   // рабочие координаты -> пиксели слоя
      c.lineJoin = 'bevel'; c.lineCap = 'butt';
      strokeSegs(c, [list], Infinity, 1);
      buckets.push({
        list, cv,
        tsMin: Math.min(...list.map(s => s.ts)),
        endMax: Math.max(...list.map(s => s.ts + s.dur))
      });
    }
    // один общий слой "всё нарисовано" - для фазы заливки
    allCv = document.createElement('canvas');
    allCv.width = buckets[0].cv.width; allCv.height = buckets[0].cv.height;
    const ac = allCv.getContext('2d');
    for (const b of buckets) ac.drawImage(b.cv, 0, 0);
    allEnd = Math.max(...buckets.map(b => b.endMax));
  }

  /* ---------- мягкие светящиеся спрайты ---------- */
  function makeSprite(size, stops) {
    const c = document.createElement('canvas'); c.width = c.height = size;
    const x = c.getContext('2d'), r = size / 2;
    const g = x.createRadialGradient(r, r, 0, r, r, r);
    stops.forEach(([o, col]) => g.addColorStop(o, col));
    x.fillStyle = g; x.fillRect(0, 0, size, size);
    return c;
  }
  const glowSprite = makeSprite(64, [[0, 'rgba(210,240,255,.85)'], [0.18, 'rgba(140,210,255,.38)'], [0.5, 'rgba(90,170,255,.09)'], [1, 'rgba(80,160,255,0)']]);
  const coreSprite = makeSprite(16, [[0, 'rgba(255,255,255,1)'], [0.45, 'rgba(255,255,255,.7)'], [1, 'rgba(255,255,255,0)']]);
  function sprite(c, sp, x, y, size, a) {
    c.globalAlpha = a;
    c.drawImage(sp, x - size / 2, y - size / 2, size, size);
  }

  function drawOutlines(now, fillP) {
    if (t <= 0 || fillP >= 1) return;
    const outA = 1 - 0.92 * fillP;
    const PRE = CFG.SPARK_FLY;

    // 1) завершённые слои - одной картинкой; 2) остальные - линиями
    const live = [];
    ctx.save();
    ctx.globalAlpha = outA;
    if (allCv && t >= allEnd) {
      ctx.drawImage(allCv, OX, OY, DW, DH);
    } else {
      for (const b of buckets) {
        if (t >= b.endMax) ctx.drawImage(b.cv, OX, OY, DW, DH);
        else if (t > b.tsMin) live.push(b.list);
      }
    }
    ctx.restore();

    ctx.save();
    ctx.translate(OX, OY);
    ctx.scale(S, S);
    ctx.lineJoin = 'bevel'; ctx.lineCap = 'butt';
    if (live.length) strokeSegs(ctx, live, t, outA);

    // крошечные светящиеся искры: проявляются на месте и бегут по линии
    ctx.globalCompositeOperation = 'lighter';
    const px = 1 / S;                                   // 1 css-пиксель в рабочих координатах
    ctx.beginPath();
    let si = 0;
    for (const sg of segs) {
      si++;
      let hx, hy, a;
      if (t < sg.ts) {                                  // искра зажигается в начале линии
        const u = (t - (sg.ts - PRE)) / PRE;
        if (u <= 0) continue;
        hx = sg.xy[0]; hy = sg.xy[1]; a = u * u;
      } else {
        const u = (t - sg.ts) / sg.dur;
        let m;
        if (u < 1) {
          m = Math.max(1, Math.floor(easeSine(u) * sg.n)) - 1; a = 1;
          // "раскалённый" след за головой
          const k0 = Math.max(0, m - 7);
          ctx.moveTo(sg.xy[k0 * 2], sg.xy[k0 * 2 + 1]);
          for (let j = k0 + 1; j <= m; j++) ctx.lineTo(sg.xy[j * 2], sg.xy[j * 2 + 1]);
        } else {                                        // на конце искра медленно гаснет
          const v = (t - sg.ts - sg.dur) / 0.6;
          if (v >= 1) continue;
          m = sg.n - 1; a = 1 - v;
        }
        hx = sg.xy[m * 2]; hy = sg.xy[m * 2 + 1];
      }
      a *= 0.72 + 0.28 * Math.sin(now * 38 + si * 1.7);  // лёгкое мерцание
      sprite(ctx, glowSprite, hx, hy, 8 * px, a * 0.55 * outA);
      sprite(ctx, coreSprite, hx, hy, 2.4 * px, a * outA);
    }
    ctx.globalAlpha = 1;
    ctx.strokeStyle = `rgba(235,250,255,${0.8 * outA})`;
    ctx.lineWidth = 1.2 * px;
    ctx.stroke();

    // редкие блики на линиях: маленькая звёздочка вспыхивает и гаснет
    for (const gl of glints) {
      const sg = gl.sg;
      if (t <= sg.ts) continue;
      const f = easeSine(clamp((t - sg.ts) / sg.dur));
      if (f * sg.n <= gl.idx) continue;
      const tw = Math.pow(Math.max(0, Math.sin(now * gl.sp + gl.ph)), 6);   // короткая вспышка
      if (tw < 0.02) continue;
      const x = sg.xy[gl.idx * 2], y = sg.xy[gl.idx * 2 + 1];
      sprite(ctx, glowSprite, x, y, (4 + 7 * tw) * px, tw * 0.9 * outA);
      sprite(ctx, coreSprite, x, y, 2 * px, tw * outA);
      if (tw > 0.45) {
        ctx.globalAlpha = (tw - 0.45) * outA;
        ctx.strokeStyle = 'rgba(220,245,255,1)'; ctx.lineWidth = 0.6 * px;
        const L = 5 * tw * px;
        ctx.beginPath(); ctx.moveTo(x - L, y); ctx.lineTo(x + L, y); ctx.moveTo(x, y - L); ctx.lineTo(x, y + L); ctx.stroke();
      }
    }
    ctx.globalAlpha = 1;
    ctx.restore();
  }

  function drawFill(fillP) {
    if (fillP <= 0) return;
    const u = (t - CFG.SHIMMER_START) / CFG.SHIMMER_DUR;
    const shimOn = u > 0 && u < 1;
    ctx.imageSmoothingEnabled = true;
    ctx.imageSmoothingQuality = 'high';
    if (fillP >= 1 && !shimOn) {
      ctx.drawImage(fullCanvas, OX, OY, DW, DH);
    } else {
      paintReveal(fillP, shimOn ? lerp(-0.2, 1.3, easeSine(u)) : 0, shimOn);
      ctx.drawImage(revealCv, OX, OY, DW, DH);
    }
  }

  function drawVignette() {
    const g = ctx.createRadialGradient(VW / 2, VH * 0.45, Math.min(VW, VH) * 0.35, VW / 2, VH * 0.45, Math.hypot(VW, VH) * 0.62);
    g.addColorStop(0, 'rgba(4,2,10,0)');
    g.addColorStop(1, 'rgba(4,2,10,0.62)');
    ctx.fillStyle = g;
    ctx.fillRect(0, 0, VW, VH);
  }

  function drawStars(now) {
    const appear = smooth(CFG.FILL_START + 1, CFG.FILL_END, t);
    if (appear <= 0) return;
    ctx.save();
    ctx.globalCompositeOperation = 'lighter';
    for (const d of dust) {                              // еле заметные пылинки
      const x = d.x * VW + Math.sin(now * 0.25 + d.ph) * d.sw;
      const y = (((d.y - now * d.v) % 1) + 1) % 1 * VH;
      const tw = 0.35 + 0.65 * Math.pow(0.5 + 0.5 * Math.sin(now * 0.9 + d.ph * 3), 2);
      sprite(ctx, glowSprite, x, y, d.r * 5, appear * tw * 0.35);
      sprite(ctx, coreSprite, x, y, d.r * 1.4, appear * tw * 0.5);
    }
    ctx.globalAlpha = 1;
    for (const s of stars) {
      const vis = clamp(appear * 1.6 - s.d * 0.6);
      if (vis <= 0) continue;
      const tw = Math.pow(0.5 + 0.5 * Math.sin(now * s.sp + s.ph), 2);
      const x = s.x * VW, y = s.y * VH, r = s.r * (0.6 + tw);
      ctx.fillStyle = `rgba(200,240,255,${0.85 * tw * vis})`;
      ctx.beginPath(); ctx.arc(x, y, r, 0, 6.2832); ctx.fill();
      ctx.strokeStyle = `rgba(200,240,255,${0.5 * tw * vis})`;
      ctx.lineWidth = 0.7;
      ctx.beginPath();
      ctx.moveTo(x - r * 3.2, y); ctx.lineTo(x + r * 3.2, y);
      ctx.moveTo(x, y - r * 3.2); ctx.lineTo(x, y + r * 3.2);
      ctx.stroke();
    }
    ctx.restore();
  }

  function drawText() {
    if (t < CFG.TEXT_START) return;
    ctx.save();
    ctx.font = `italic 500 ${fontPx}px "Cormorant Garamond", Georgia, serif`;
    ctx.textBaseline = 'alphabetic';
    for (const w of textLayout) {
      const a = easeOut(clamp((t - (CFG.TEXT_START + w.k * CFG.WORD_GAP)) / CFG.WORD_DUR));
      if (a <= 0) continue;
      ctx.globalAlpha = a;
      ctx.shadowColor = 'rgba(120,230,200,.65)';
      ctx.shadowBlur = 14 * a;
      ctx.fillStyle = 'rgb(232,247,246)';
      ctx.fillText(w.w, w.x, w.y + (1 - a) * 14);
    }
    ctx.restore();
  }

  /* ================= цикл и кнопка ================= */
  let last = performance.now();
  function frame(now) {
    const dt = Math.min(0.05, (now - last) / 1000);
    last = now;
    if (dir !== 0) {
      t += dir * dt * (dir < 0 ? CFG.UNDO_SPEED : 1);
      if (t >= END_T) { t = END_T; dir = 0; }
      else if (t <= 0) { t = 0; dir = 0; }
    }
    render(now / 1000);
    requestAnimationFrame(frame);
  }

  function setLabel(text) {
    if (label.textContent === text) return;
    btn.classList.add('swap');
    setTimeout(() => { label.textContent = text; btn.classList.remove('swap'); }, 150);
  }

  btn.addEventListener('click', () => {
    // t > 0 и не идёт анимация вперёд -> картинка собрана (или собирается) -> исчезнуть
    const assembled = dir > 0 || (dir === 0 && t > 0);
    dir = assembled ? -1 : 1;
    setLabel(dir > 0 ? 'Исчезнуть' : 'Собрать');
  });

  window.addEventListener('resize', resize);
  if (document.fonts && document.fonts.ready) document.fonts.ready.then(resize);

  // для отладки: assembly.seek(секунды)
  window.assembly = { seek(x) { t = clamp(x, 0, END_T); dir = 0; }, get end() { return END_T; } };

  /* ================= старт ================= */
  resize();
  const img = new Image();
  img.onload = () => {
    analyse(img);
    ready = true;
    resize();
    label.textContent = 'Собрать';
    btn.disabled = false;
  };
  img.onerror = () => { label.textContent = 'Нет картинки'; };
  img.src = window.PHOTO_SRC;
  requestAnimationFrame(frame);
})();