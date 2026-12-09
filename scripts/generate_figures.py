#!/usr/bin/env python3
"""Generate 3 publication-grade 300-DPI STIX figures for Discovery Cycle #24."""
from __future__ import annotations

import itertools
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "axes.titlesize": 10.4,
    "axes.labelsize": 9.6,
    "xtick.labelsize": 8.6,
    "ytick.labelsize": 8.6,
    "legend.fontsize": 7.3,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

OUT = Path(__file__).resolve().parent.parent / "figures"
OUT.mkdir(parents=True, exist_ok=True)


def wedge2(Q: np.ndarray) -> np.ndarray:
    m = Q.shape[0]
    pairs = list(itertools.combinations(range(m), 2))
    d = len(pairs)
    W = np.empty((d, d), dtype=float)
    for r, (i, j) in enumerate(pairs):
        for c, (k, l) in enumerate(pairs):
            W[r, c] = Q[i, k] * Q[j, l] - Q[i, l] * Q[j, k]
    return W


def make_fig1_grassmann_universal_laws():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    ms = np.arange(3, 17, dtype=float)
    dims = ms * (ms - 1.0) / 2.0

    # Panel (a): Universal Lambda^2(O(m)) L4 floor (3/2)(1 - 1/m) vs Hadamard (1) vs Grover & Hadamard-exterior
    floor_l4 = 1.5 * (1.0 - 1.0 / ms)
    had_ext = 2.0 - 2.0 / ms
    grover_l4 = (ms - 1.0) * (ms**4 - 16 * ms**3 + 96 * ms**2 - 224 * ms + 192) / (2.0 * ms**3)

    ax1.axhline(1.0, color="#64748b", lw=1.3, ls=":", label=r"Full $\mathrm{O}(\binom{m}{2})$ Hadamard floor ($1$)")
    ax1.axhline(1.5, color="#1d4ed8", lw=1.1, ls="--", alpha=0.65, label=r"Asymptotic Plücker wall ($3/2$)")
    ax1.plot(ms, floor_l4, "o-", color="#1d4ed8", lw=2.1, ms=4.8, label=r"Universal Plücker floor $\frac{3}{2}(1 - 1/m)$ (Thm. 4.2)")
    ax1.plot(ms[1::4], had_ext[1::4], "s-", color="#0f766e", lw=1.9, ms=5.5, label=r"Hadamard $\Lambda^2(H_m/\sqrt{m})$ ($2 - 2/m$)")
    ax1.plot(ms[:6], grover_l4[:6], "D--", color="#dc2626", lw=1.8, ms=5.2, label=r"Grover $\Lambda^2(I_m - \frac{2}{m}J_m)$ ($m \leq 8$)")

    # Highlight m=6 Ad(SU(4)) barrier vs O_15^*
    ax1.scatter([6], [57.0 / 50.0], s=75, color="#7c3aed", marker="^", zorder=8, label=r"$\mathrm{SO}(15)$ $O_{15}^*$ ($57/50 = 1.14$, unreachable)")
    ax1.scatter([6], [5.0 / 3.0], s=95, color="#dc2626", marker="*", zorder=9, label=r"2-qubit $W(15,9)/3 = \Lambda^2(G_6)$ ($5/3$)")
    ax1.scatter([7], [2853.0 / 1372.0 - 72.0 * math.sqrt(2.0) / 343.0], s=70, color="#059669", marker="P", zorder=8,
                label=r"$\Lambda^2(O_7^*)$ ($1.7826 < 723/343$)")
    ax1.annotate(r"$\mathrm{SU}(4)$ barrier: $5/4 > 57/50$", xy=(6, 1.25), xytext=(8.2, 1.08),
                 fontsize=7.9, color="#1d4ed8", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#1d4ed8", lw=1.0))

    ax1.set_xlim(2.5, 16.5)
    ax1.set_ylim(0.92, 2.75)
    ax1.set_xlabel(r"Base orthogonal dimension $m$")
    ax1.set_ylabel(r"Fourth-power norm $\|\Lambda^2(Q)\|_4^4$")
    ax1.set_title(r"(a) Universal $\Lambda^2(\mathrm{O}(m))$ non-Hadamard $\ell^4$ gap")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.93, fontsize=6.6)

    # Panel (b): Normalized L1 ceiling cot(pi/(2m)) / sqrt(C(m,2)) -> 2*sqrt(2)/pi = 0.900316 < 1
    cots = 1.0 / np.tan(math.pi / (2.0 * ms))
    ratio_l1 = cots / np.sqrt(dims)
    asymp = 2.0 * math.sqrt(2.0) / math.pi

    ax2.axhline(1.0, color="#64748b", lw=1.3, ls=":", label=r"Cauchy-Schwarz ratio ($1$)")
    ax2.axhline(asymp, color="#dc2626", lw=1.4, ls="--", label=r"Asymptotic wall $2\sqrt{2}/\pi \approx 0.9003$")
    ax2.plot(ms, ratio_l1, "s-", color="#0f766e", lw=2.1, ms=5.0, label=r"Grassmann ceiling $\cot(\pi/(2m))/\sqrt{\binom{m}{2}}$")

    # Mark m=6 SU(4) vs O_15^*
    o15_ratio = 57.0 / (15.0 ** 1.5)
    su4_ceil_ratio = (30.0 + 15.0 * math.sqrt(3.0)) / (15.0 ** 1.5)
    su4_num_ratio = 52.046987 / (15.0 ** 1.5)
    ax2.scatter([6], [o15_ratio], s=75, color="#7c3aed", marker="^", zorder=8, label=r"$\mathrm{SO}(15)$ $O_{15}^*$: $57/15^{3/2} = 0.9812$")
    ax2.scatter([6], [su4_num_ratio], s=85, color="#dc2626", marker="*", zorder=8, label=r"$\mathrm{SU}(4)$ max $\ell^1$: $52.047/15^{3/2} = 0.8959$")
    ax2.annotate(r"$m=6$: $55.98 < 57$", xy=(6, su4_ceil_ratio), xytext=(8.6, 0.962),
                 fontsize=7.9, color="#0f766e", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#0f766e", lw=1.0))

    ax2.set_xlim(2.5, 16.5)
    ax2.set_ylim(0.875, 1.015)
    ax2.set_xlabel(r"Base orthogonal dimension $m$")
    ax2.set_ylabel(r"Normalized $\ell^1$-ratio $\|\Lambda^2(Q)\|_1 / \binom{m}{2}^{3/2}$")
    ax2.set_title(r"(b) Exact $\cot(\pi/(2m))$ Grassmannian $\ell^1$ compression")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.93, fontsize=6.7)

    fig.savefig(OUT / "fig1_grassmann_universal_non_hadamard_laws.png", bbox_inches="tight")
    plt.close(fig)


def make_fig2_su4_phase_diagram_and_inversion():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # Panel (a): (||R_U||_4^4, ||R_U||_1) Phase Diagram on Ad(SU(4)) = Lambda^2(SO(6)) vs SO(15) O_15^*
    rng = np.random.default_rng(2026)
    l4_s, l1_s = [], []
    for _ in range(1200):
        Q, _ = np.linalg.qr(rng.normal(size=(6, 6)))
        if np.linalg.det(Q) < 0:
            Q[:, 0] *= -1
        W = wedge2(Q)
        l4_s.append(float(np.sum(W**4)))
        l1_s.append(float(np.sum(np.abs(W))))

    ax1.scatter(l4_s, l1_s, s=7, alpha=0.30, color="#475569", edgecolors="none", zorder=2, label=r"Haar $\mathrm{Ad}(\mathrm{SU}(4)) = \Lambda^2(\mathrm{SO}(6))$ (1,200)")
    ax1.axvline(1.25, color="#1d4ed8", lw=1.6, ls="--", label=r"Plücker $\mathrm{SU}(4)$ floor $5/4 = 1.25$ (Thm. 4.2)")
    ax1.axhline(30.0 + 15.0 * math.sqrt(3.0), color="#0f766e", lw=1.5, ls="--", label=r"Grassmann $\mathrm{SU}(4)$ ceiling $30+15\sqrt{3} \approx 55.98$")

    # Forbidden O_15^* point in SO(15) \ Ad(SU(4))
    ax1.scatter([57.0 / 50.0], [57.0], s=85, facecolors="none", edgecolors="#7c3aed", lw=2.0, zorder=8,
                label=r"$\mathrm{SO}(15)$ $O_{15}^*$: $(57/50, 57)$ (forbidden!)")
    ax1.scatter([5.0 / 3.0], [45.0], s=105, color="#dc2626", marker="*", zorder=9,
                label=r"$\Lambda^2(G_6) = W(15,9)/3$: $(5/3, 45)$ (rigid $\min \ell^4$)")
    ax1.scatter([219.0 / 125.0], [51.0], s=75, color="#1d4ed8", marker="D", zorder=9,
                label=r"$\Lambda^2(C_6/\sqrt{5})$: $(219/125, 51)$ (index-5 saddle)")
    ax1.scatter([1.855124], [52.046987], s=70, color="#059669", marker="^", zorder=9,
                label=r"$\mathrm{SU}(4)$ $\ell^1$-extremizer: $(1.855, 52.047)$")

    ax1.annotate(r"Lie-algebraic gap!", xy=(1.14, 57.0), xytext=(1.42, 57.2),
                 fontsize=7.9, color="#7c3aed", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#7c3aed", lw=1.0))

    ax1.set_xlim(1.05, 3.85)
    ax1.set_ylim(34.0, 59.5)
    ax1.set_xlabel(r"Fourth-power norm $\|R_U\|_4^4 = \|\Lambda^2(Q)\|_4^4$")
    ax1.set_ylabel(r"Entrywise $\ell^1$-norm $\|R_U\|_1 = \|\Lambda^2(Q)\|_1$")
    ax1.set_title(r"(a) Exact $\mathrm{Ad}(\mathrm{SU}(4))$ realizability barriers & bifurcation")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.93, fontsize=6.4)

    # Panel (b): Hierarchy Inversion SO(6) -> Lambda^2(SO(6)) = Ad(SU(4))
    names = [r"$C_6/\sqrt{5}$", r"EW $Q_6$", r"$H_2/\sqrt{2} \otimes G_3$", r"Grover $G_6$"]
    so6_vals = [1.2, (401 - 40 * math.sqrt(10)) / 225, 11 / 9, 14 / 9]
    su4_vals = [219 / 125, 1.7129486, 142 / 81, 5 / 3]
    x = np.arange(len(names))
    w = 0.34
    b1 = ax2.bar(x - w / 2, so6_vals, width=w, color="#1d4ed8", alpha=0.85, label=r"Base $\|Q\|_4^4$ on $\mathrm{SO}(6)$")
    b2 = ax2.bar(x + w / 2, su4_vals, width=w, color="#dc2626", alpha=0.85, label=r"Exterior $\|\Lambda^2(Q)\|_4^4$ on $\mathrm{Ad}(\mathrm{SU}(4))$")

    for rect, v in zip(b1, so6_vals):
        ax2.text(rect.get_x() + rect.get_width() / 2, v + 0.025, f"{v:.3f}", ha="center", va="bottom", fontsize=7.2, color="#1e3a8a")
    for rect, v in zip(b2, su4_vals):
        ax2.text(rect.get_x() + rect.get_width() / 2, v + 0.025, f"{v:.3f}", ha="center", va="bottom", fontsize=7.2, color="#991b1b")

    ax2.annotate("Min on SO(6)\n" + r"$\to$ Saddle (idx 5)", xy=(0.17, 1.84), xytext=(0.45, 2.12),
                 fontsize=7.4, color="#1e3a8a", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#1e3a8a", lw=1.0))
    ax2.annotate("Worst on SO(6)\n" + r"$\to$ Rigid min (idx 0)", xy=(3.17, 1.76), xytext=(2.00, 2.08),
                 fontsize=7.4, color="#991b1b", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#991b1b", lw=1.0))

    ax2.set_xticks(x)
    ax2.set_xticklabels(names, fontsize=8.4)
    ax2.set_ylim(0.95, 2.38)
    ax2.set_ylabel(r"Fourth-power norm")
    ax2.set_title(r"(b) Complete $\ell^4$ hierarchy inversion under $\Lambda^2$")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.93, fontsize=7.0)

    fig.savefig(OUT / "fig2_su4_realizability_and_hierarchy_inversion.png", bbox_inches="tight")
    plt.close(fig)


def make_fig3_hessian_spectra_and_morse_reversal():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35), constrained_layout=True)

    # Panel (a): Exact Rational Riemannian Hessian Spectra of ||Lambda^2(Q)||_4^4 on so(4), so(5), so(6)
    e4 = [1.0] * 6
    e5 = [108 / 125] * 6 + [264 / 125] * 4
    e6_g = [8 / 9] * 10 + [32 / 9] * 5
    e6_c = [-64 / 625] * 5 + [184 / 125] * 6 + [232 / 125] * 4

    ax1.axhline(0.0, color="#334155", lw=1.3, ls="--", label=r"Stability threshold $\lambda = 0$")
    ax1.plot(range(1, 7), e4, "o-", color="#059669", lw=2.0, ms=5.2, label=r"$H_4/2$ on $\mathfrak{so}(4)$: $\{1^{[6]}\} > 0$ (idx 0)")
    ax1.plot(range(1, 11), e5, "s-", color="#7c3aed", lw=2.0, ms=5.0, label=r"$G_5$ on $\mathfrak{so}(5)$: $\{108/125^{[6]},\, 264/125^{[4]}\} > 0$ (idx 0)")
    ax1.plot(range(1, 16), e6_g, "^-", color="#dc2626", lw=2.1, ms=5.2, label=r"$G_6 \mapsto W(15,9)/3$: $\{8/9^{[10]},\, 32/9^{[5]}\} > 0$ (idx 0)")
    ax1.plot(range(1, 16), e6_c, "D--", color="#1d4ed8", lw=2.0, ms=5.0, label=r"$C_6/\sqrt{5}$ on $\mathfrak{so}(6)$: $\{-64/625^{[5]},\dots\}$ (idx 5!)")

    ax1.annotate(r"5 unstable modes ($-64/625$)", xy=(3, -64 / 625), xytext=(5.5, -0.35),
                 fontsize=7.8, color="#1d4ed8", fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color="#1d4ed8", lw=1.0))

    ax1.set_xlim(0.5, 15.6)
    ax1.set_ylim(-0.55, 4.15)
    ax1.set_xlabel(r"Ordered tangent mode index $j \in \{1,\dots,\binom{m}{2}\}$")
    ax1.set_ylabel(r"Riemannian Hessian eigenvalue $\lambda_j(\mathrm{Hess}\,g)$")
    ax1.set_title(r"(a) Exact rational $\Lambda^2$ Hessian spectra & Morse index 5")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.93, fontsize=6.7)

    # Panel (b): Two-Qubit Gate Magic M_2(U) Ceiling Hierarchy (Bits)
    labels = [
        "Product\n$U_1 \\otimes U_2$",
        "$\\Lambda^2(C_6/\\sqrt{5})$\n(saddle)",
        "$R_{U_{15,9}} \\sim \\Lambda^2(\\widetilde{G}_6)$\n(rigid max)",
        "Plücker $\\mathrm{SU}(4)$\nceiling (Thm. 4.2)",
        "$\\mathrm{SO}(15)$ $O_{15}^*$\n(forbidden)",
        "Cauchy-Schwarz\nHadamard wall",
    ]
    bits = [
        math.log2(81.0 / 25.0),
        math.log2(16.0 / (1.0 + 219.0 / 125.0)),
        math.log2(6.0),
        math.log2(64.0 / 9.0),
        math.log2(800.0 / 107.0),
        3.0,
    ]
    colors = ["#64748b", "#1d4ed8", "#dc2626", "#0f766e", "#7c3aed", "#334155"]
    y = np.arange(len(labels))
    bars = ax2.barh(y, bits, height=0.58, color=colors, alpha=0.88)
    for rect, val in zip(bars, bits):
        ax2.text(val + 0.025, rect.get_y() + rect.get_height() / 2, f"{val:.4f} bits", va="center", ha="left", fontsize=7.8, fontweight="bold")
    ax2.axvline(math.log2(64.0 / 9.0), color="#0f766e", lw=1.3, ls="--", alpha=0.8)
    ax2.set_yticks(y)
    ax2.set_yticklabels(labels, fontsize=7.7)
    ax2.set_xlim(1.5, 3.38)
    ax2.set_xlabel(r"2-qubit stabilizer Rényi gate magic $M_2(U)$ (bits)")
    ax2.set_title(r"(b) Exact 2-qubit gate-magic hierarchy below 3 bits")

    fig.savefig(OUT / "fig3_hessian_morse_reversal_and_magic_ladder.png", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1_grassmann_universal_laws()
    make_fig2_su4_phase_diagram_and_inversion()
    make_fig3_hessian_spectra_and_morse_reversal()
    print("FIGURES_OK")
