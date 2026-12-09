# Exact Plücker–Grassmannian $\ell^4$ and $\ell^1$ Extremal Laws, Universal $\Lambda^2(\mathrm{O}(m))$ Non-Hadamard Ceilings, Hierarchy Inversion on $\mathrm{Ad}(\mathrm{SU}(4)) = \Lambda^2(\mathrm{SO}(6))$, and Lie-Algebraic Realizability Barriers for Two-Qubit Gate Magic

**Author:** Lluis Eriksson  
**Date:** December 9, 2026  
**License:** MIT (code) / CC-BY-4.0 (manuscript)

## Overview

This repository contains the complete 5-layer formal and exact-algebraic verification suite accompanying the manuscript:

1. **Layer 1 (`verify_plucker_grassmannian_magic.py`):** AST-audited zero-float / zero-`complex` / zero-`ast.Div` exact-$\mathbb{Q}$ and $\mathbb{Q}(\sqrt{d})$ verifier (`16/16` checks `C01`–`C16`, `MANIFEST.json`).
2. **Layer 2 (`lean/PluckerGrassmannianMagic.lean`):** Standalone zero-import constructive Lean 4.36.0 formalization (`34` theorems compiled under `-DwarningAsError=true`, `0 sorryAx`, `0 Classical.choice`), including the universal $S_m$-Schur Riemannian Hessian Morse phase transition at $m = 7 \to 8$.
3. **Layer 3 (`tests/test_adversarial.py`):** Adversarial `pytest` suite (`33` tests) verifying random Grassmannians $\mathrm{Gr}(2, \mathbb{R}^m)$, cyclic tridiagonal inverses of sine-distance matrices, $\mathrm{SU}(4)$ Pauli transfer matrices, explicit $U_{15,9} = \frac{1}{\sqrt{6}}(II + iXI + iYX + iYY - iYZ + iZI) \leftrightarrow \Lambda^2(D_1 G_6)$, finite-difference Riemannian Hessians on $\mathfrak{so}(3)$–$\mathfrak{so}(8)$, Hodge star decomposition on $\mathrm{SO}(4)$, and all Table 1 entries.
4. **Layer 4 (`scripts/generate_figures.py`):** Deterministic 300-DPI STIX figure generator (Figures 1–3).
5. **Layer 5 (`paper/main.tex`, `paper/references.bib`):** Self-contained LaTeX manuscript compiled in 4 passes (`pdflatex + bibtex`, 0 warnings, 0 overfull boxes).

## Quick Reproduction

```bash
python3 verify_plucker_grassmannian_magic.py
lean -DwarningAsError=true lean/PluckerGrassmannianMagic.lean
pytest -q
python3 scripts/generate_figures.py
cd paper && pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```
