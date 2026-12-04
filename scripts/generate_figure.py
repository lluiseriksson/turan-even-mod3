"""Generate publication-grade 2-panel vector figure for the Mod-3 Handshaking
Breakthrough on Turan's 1941 Clique Problem pi(K_{r+1}^{(r)}) for even r == 2 (mod 6)."""

import math
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT_PDF = ROOT / "figures" / "mod3_turan_bounds.pdf"
OUT_PNG = ROOT / "figures" / "mod3_turan_bounds.png"
OUT_PDF.parent.mkdir(parents=True, exist_ok=True)


def spf(n: int) -> int:
    d = 2
    while d * d <= n:
        if n % d == 0:
            return d
        d += 1
    return n


def delta_ours(r: int) -> float:
    return 2.0 * (r - 5) / (r * (r + 3) * (r * r + 4 * r + 6))


def delta_lz(r: int) -> float:
    p = spf(r - 1)
    # Use log10 carefully to avoid float overflow for large p (e.g. p = 31)
    log_num = math.log10(1.0 - r ** (-(p - 1))) + 2.0 * math.log10(r - 1)
    log_den = math.log10(2.0) + p * math.log10(r) + math.log10(math.comb(r + p, p - 1) + math.comb(r + 1, 2))
    return 10.0 ** (log_num - log_den)


def main() -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.0, 4.1), dpi=300)

    # Panel (a): Log10 deficit below de Caen (1 - 1/r) across even r == 2 (mod 6)
    rs = [8, 14, 20, 26, 32]
    d_ours = [delta_ours(r) for r in rs]
    d_lz = [delta_lz(r) for r in rs]
    # Also plot Lu-Zhao's best even-r envelope 1/(2 r^3) (achieved only when r == 4 mod 6, p = 3)
    r_smooth = np.linspace(8, 33, 200)
    ours_smooth = [2.0 * (x - 5) / (x * (x + 3) * (x * x + 4 * x + 6)) for x in r_smooth]
    lz_best_p3 = [1.0 / (2.0 * x**3) for x in r_smooth]

    ax1.semilogy(r_smooth, ours_smooth, "-", color="#0b5394", lw=2.0, label=r"Theorem 1 ($r \equiv 2\ (\mathrm{mod}\ 6)$): $\sim 2/r^3$")
    ax1.semilogy(rs, d_ours, "o", color="#0b5394", ms=6.5, zorder=5)
    ax1.semilogy(r_smooth, lz_best_p3, "--", color="#6aa84f", lw=1.4, label=r"Lu--Zhao best case ($r \equiv 4\ (\mathrm{mod}\ 6)$, $p=3$): $\sim 1/(2r^3)$")
    ax1.semilogy(rs, d_lz, "s--", color="#cc0000", lw=1.4, ms=5.8, label=r"Lu--Zhao (2009) on $r \equiv 2\ (\mathrm{mod}\ 6)$ ($p=\mathrm{spf}(r{-}1)$)")

    # Annotate massive gain factors
    annots = [
        (8,  2.3e-9,  r"$2.88\times 10^5\times$", (16, -14)),
        (14, 6.1e-21, r"$4.79\times 10^{16}\times$", (0, -15)),
        (20, 5.5e-34, r"$2.43\times 10^{29}\times$", (0, -15)),
        (26, 8.3e-10, r"$8.57\times 10^4\times$ ($p{=}5$)", (-12, -16)),
        (32, 1.2e-62, r"$3.41\times 10^{57}\times$", (-22, 12)),
    ]
    for r_val, y_val, txt, offset in annots:
        ax1.annotate(
            txt, xy=(r_val, y_val), xytext=offset,
            textcoords="offset points", ha="center", fontsize=7.6, color="#990000",
            fontweight="bold",
        )

    ax1.set_title(r"(a) Deficit $\delta(r) = (1 - 1/r) - U(r)$ Below de Caen (1983)")
    ax1.set_xlabel(r"Even uniformity $r \equiv 2\ (\mathrm{mod}\ 6)$")
    ax1.set_ylabel(r"Deficit $\delta(r)$ below $1 - 1/r$ (log scale)")
    ax1.set_xticks(rs)
    ax1.set_xlim(6.5, 34.5)
    ax1.set_ylim(1e-68, 1e-1)
    ax1.grid(True, which="major", alpha=0.28, linestyle=":")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel (b): Finite-N two-term envelope for K_9^(8) vs de Caen 7/8 and Lu-Zhao 2009
    r0 = 8
    B8 = 327.0 / 374.0
    a8 = 2.0 * 8 * 9 / (11 * (64 + 32 + 6))
    Ns = np.logspace(np.log10(600), np.log10(20000), 300)
    env_two = B8 * (1.0 + a8 / (Ns - r0 - 2.0) + (1.0 - a8) / (Ns - r0 - 1.0))
    env_one = B8 * (Ns - r0 - 1.0) / (Ns - r0 - 2.0)

    ax2.semilogx(Ns, [7.0 / 8.0] * len(Ns), "--", color="#555555", lw=1.4, label=r"de Caen (1983) & Lu--Zhao (2009): $0.87500000$")
    ax2.semilogx(Ns, env_one, ":", color="#3d85c6", lw=1.6, label=r"Single-term envelope $\frac{N-9}{N-10}\cdot \frac{327}{374}$")
    ax2.semilogx(Ns, env_two, "-", color="#0b5394", lw=2.2, label=r"Two-term envelope (Theorem 1)")
    ax2.axhline(B8, color="#117733", linestyle="-.", lw=1.3, label=r"Asymptotic limit $B(8) = 327/374 \approx 0.874332$")

    # Mark exact crossover N = 1319
    ax2.axvline(1319, color="#cc0000", linestyle=":", lw=1.1, alpha=0.8)
    ax2.plot([1319], [7.0 / 8.0], "o", color="#cc0000", ms=5.5, zorder=6)
    ax2.annotate(
        r"Crossover $N = 1319$", xy=(1319, 0.875), xytext=(1550, 0.87542),
        fontsize=8.2, color="#990000", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#990000", lw=0.9),
    )

    ax2.set_title(r"(b) Non-Asymptotic Finite-$N$ Envelope for $K_9^{(8)}$ ($r = 8$)")
    ax2.set_xlabel(r"Number of vertices $N$ (log scale)")
    ax2.set_ylabel(r"Upper bound on $\mathrm{ex}(N, K_9^{(8)}) / \binom{N}{8}$")
    ax2.set_xlim(600, 20000)
    ax2.set_ylim(0.87415, 0.8760)
    ax2.grid(True, which="major", alpha=0.28, linestyle=":")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    plt.tight_layout()
    fig.savefig(OUT_PDF, bbox_inches="tight")
    fig.savefig(OUT_PNG, dpi=220, bbox_inches="tight")
    print(f"Wrote {OUT_PDF} ({OUT_PDF.stat().st_size:,} B) and {OUT_PNG}")


if __name__ == "__main__":
    main()
