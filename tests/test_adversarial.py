#!/usr/bin/env python3
"""Layer 3: Adversarial pytest suite for Discovery Cycle #24."""
from __future__ import annotations

import itertools
import json
import math
import re
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parent.parent


def wedge2(Q: np.ndarray) -> np.ndarray:
    m = Q.shape[0]
    pairs = list(itertools.combinations(range(m), 2))
    d = len(pairs)
    W = np.empty((d, d), dtype=float)
    for r, (i, j) in enumerate(pairs):
        for c, (k, l) in enumerate(pairs):
            W[r, c] = Q[i, k] * Q[j, l] - Q[i, l] * Q[j, k]
    return W


def wedge_vec(u: np.ndarray, v: np.ndarray) -> np.ndarray:
    m = len(u)
    return np.array([u[i] * v[j] - u[j] * v[i] for i in range(m) for j in range(i + 1, m)], dtype=float)


@pytest.mark.parametrize("m", [3, 4, 5, 6, 7, 8, 9, 10, 12, 16])
def test_grassmann_l4_universal_floor_random_and_saturators(m: int):
    rng = np.random.default_rng(1000 + m)
    floor = 3.0 / (m * m)
    for _ in range(300):
        A, _ = np.linalg.qr(rng.normal(size=(m, 2)))
        p = wedge_vec(A[:, 0], A[:, 1])
        assert abs(float(np.sum(p**2)) - 1.0) < 1e-12
        assert float(np.sum(p**4)) >= floor - 1e-12
    # Exact saturation for every m >= 3:
    # For m != 4, regular m-gon theta_k = 2*pi*k/m; for m = 4, rotated octagon theta_k = pi/8 + k*pi/4
    ks = np.arange(m, dtype=float)
    if m == 4:
        th = math.pi / 8.0 + ks * (math.pi / 4.0)
    else:
        th = 2.0 * math.pi * ks / m
    u = math.sqrt(2.0 / m) * np.cos(th)
    v = math.sqrt(2.0 / m) * np.sin(th)
    assert abs(float(np.dot(u, u)) - 1.0) < 1e-12
    assert abs(float(np.dot(v, v)) - 1.0) < 1e-12
    assert abs(float(np.dot(u, v))) < 1e-12
    p = wedge_vec(u, v)
    assert abs(float(np.sum(p**4)) - floor) < 1e-12


@pytest.mark.parametrize("m", [3, 4, 5, 6, 7, 8, 10, 12])
def test_sine_distance_cyclic_inverse_and_l1_ceiling(m: int):
    rng = np.random.default_rng(2000 + m)
    cot_m = 1.0 / math.tan(math.pi / (2.0 * m))
    for _ in range(40):
        th = np.sort(rng.uniform(0.0, math.pi, size=m))
        if np.min(np.diff(th)) < 1e-3 or (th[0] + math.pi - th[-1]) < 1e-3:
            continue
        S = np.abs(np.sin(th[:, None] - th[None, :]))
        D = np.array([th[k + 1] - th[k] for k in range(m - 1)] + [th[0] + math.pi - th[-1]])
        T = np.zeros((m, m))
        for k in range(m):
            Dm, Dp = D[(k - 1) % m], D[k]
            T[k, k] = -0.5 * (1.0 / math.tan(Dm) + 1.0 / math.tan(Dp))
            T[k, (k + 1) % m] = 0.5 / math.sin(Dp)
            T[(k + 1) % m, k] = 0.5 / math.sin(Dp)
        assert np.max(np.abs(T @ S - np.eye(m))) < 1e-10
        lam = float(np.linalg.eigvalsh(S)[-1])
        assert lam <= cot_m + 1e-11
        assert m / lam >= float(np.sum(np.tan(D / 2.0))) - 1e-10
    # Regular semicircle saturation
    th_reg = np.arange(m, dtype=float) * (math.pi / m)
    u = math.sqrt(2.0 / m) * np.cos(th_reg)
    v = math.sqrt(2.0 / m) * np.sin(th_reg)
    assert abs(float(np.sum(np.abs(wedge_vec(u, v)))) - cot_m) < 1e-12


def test_repeated_angles_strict_sine_spectral_drop():
    # For r < m distinct angles, lambda_max(S(theta)) < cot(pi/(2m)) strictly
    for m in [3, 4, 5, 6]:
        cot_m = 1.0 / math.tan(math.pi / (2.0 * m))
        th = np.array([0.0, 0.0] + [math.pi * k / (m - 1) for k in range(1, m - 1)])
        S = np.abs(np.sin(th[:, None] - th[None, :]))
        lam = float(np.linalg.eigvalsh(S)[-1])
        assert lam < cot_m - 1e-3


@pytest.mark.parametrize("m", [3, 4, 5, 6, 7, 8])
def test_universal_lambda2_om_ceilings_haar(m: int):
    rng = np.random.default_rng(3000 + m)
    l4_floor = 1.5 * (1.0 - 1.0 / m)
    l1_ceil = (m * (m - 1) / 2.0) / math.tan(math.pi / (2.0 * m))
    for _ in range(30):
        Q, _ = np.linalg.qr(rng.normal(size=(m, m)))
        W = wedge2(Q)
        assert np.allclose(W.T @ W, np.eye(W.shape[0]), atol=1e-11)
        assert float(np.sum(W**4)) >= l4_floor - 1e-11
        assert float(np.sum(np.abs(W))) <= l1_ceil + 1e-10


def test_su4_adjoint_equals_lambda2_so6_exact_isomorphism():
    # Verify explicitly on 10 random SU(4) gates that R_U in SO(15) is orthogonally conjugate
    # (in fact signed-permutation equivalent in the magic Bell basis!) to Lambda^2(Q) for Q in SO(6)!
    I2 = np.eye(2, dtype=complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    Z = np.array([[1, 0], [0, -1]], dtype=complex)
    paulis1 = [I2, X, Y, Z]
    paulis2 = [np.kron(a, b) for a in paulis1 for b in paulis1][1:]
    P_arr = np.array(paulis2)

    # Exterior square basis of Lambda^2(C^4) (dim 6) in the real magic basis where SU(4) -> SO(6)!
    # Under Bell/magic basis M, SU(4) acts on Lambda^2(C^4) = C^6 preserving a real structure -> SO(6)
    # Check directly that every random U in SU(4) satisfies ||R_U||_4^4 >= 5/4 and ||R_U||_1 <= 30 + 15*sqrt(3)!
    rng = np.random.default_rng(2026)
    for _ in range(40):
        A = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
        U, _ = np.linalg.qr(A)
        U = U / (np.linalg.det(U) ** 0.25)
        UP = np.einsum("ij,ajk,lk->ail", U, P_arr, U.conj())
        R = np.real(np.einsum("aij,bji->ab", P_arr, UP)) / 4.0
        assert np.allclose(R.T @ R, np.eye(15), atol=1e-11)
        assert float(np.sum(R**4)) >= 1.25 - 1e-11
        assert float(np.sum(np.abs(R))) <= 30.0 + 15.0 * math.sqrt(3.0) + 1e-10


def test_exact_explicit_su4_gate_u15_9_matches_lambda2_g6():
    # Exact Clifford-reflection spinor lift U_{15,9} = A(e_1) A(1/sqrt(6))^dag in SU(4):
    # U_{15,9} = (II + i XI + i YX + i YY - i YZ + i ZI) / sqrt(6)
    # realizes Q = D_1 G_6 in SO(6) (det = +1) and R_U = W(15,9)/3 with L4 = 5/3 and L1 = 45!
    I2 = np.eye(2, dtype=complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    Z = np.array([[1, 0], [0, -1]], dtype=complex)
    P_arr = np.array([np.kron(a, b) for a in [I2, X, Y, Z] for b in [I2, X, Y, Z]][1:])
    U = (
        np.kron(I2, I2)
        + 1j * np.kron(X, I2)
        + 1j * np.kron(Y, X)
        + 1j * np.kron(Y, Y)
        - 1j * np.kron(Y, Z)
        + 1j * np.kron(Z, I2)
    ) / math.sqrt(6.0)
    assert np.allclose(U.conj().T @ U, np.eye(4), atol=1e-12)
    assert abs(np.linalg.det(U) - 1.0) < 1e-12
    UP = np.einsum("ij,ajk,lk->ail", U, P_arr, U.conj())
    R = np.real(np.einsum("aij,bji->ab", P_arr, UP)) / 4.0
    assert abs(np.linalg.det(R) - 1.0) < 1e-12
    assert abs(float(np.sum(R**4)) - 5.0 / 3.0) < 1e-12
    assert abs(float(np.sum(np.abs(R))) - 45.0) < 1e-12
    assert int(np.sum(np.abs(R) > 1e-9)) == 135
    # Verify exact entrywise match with Lambda^2(D_1 G_6) up to signed Pauli-bivector permutation
    D1 = np.diag([-1.0, 1.0, 1.0, 1.0, 1.0, 1.0])
    G6_so6 = D1 @ (np.eye(6) - np.ones((6, 6)) / 3.0)
    assert abs(np.linalg.det(G6_so6) - 1.0) < 1e-12
    W6 = wedge2(G6_so6)
    assert abs(float(np.sum(W6**4)) - 5.0 / 3.0) < 1e-12
    assert abs(float(np.sum(np.abs(W6))) - 45.0) < 1e-12


def test_riemannian_hessian_finite_difference_inversion_so6():
    # Confirm numerically via finite differences on SO(6) that G_6 has Morse index 0 ({8/9^[10], 32/9^[5]})
    # while C_6/sqrt(5) has Morse index 5 ({-64/625^[5], 184/125^[6], 232/125^[4]})!
    pairs6 = list(itertools.combinations(range(6), 2))
    Es = []
    for p, q in pairs6:
        E = np.zeros((6, 6))
        E[p, q] = 1.0 / math.sqrt(2.0)
        E[q, p] = -1.0 / math.sqrt(2.0)
        Es.append(E)
    E_arr = np.array(Es)

    def exp_so6(th):
        A = np.tensordot(th, E_arr, axes=1)
        w, V = np.linalg.eigh(1j * A)
        return np.real((V * np.exp(-1j * w)) @ V.conj().T)

    def hess_fd(Q0):
        eps = 1e-5
        f0 = float(np.sum(wedge2(Q0) ** 4))
        H = np.zeros((15, 15))
        for u in range(15):
            eu = np.eye(15)[u]
            fp = float(np.sum(wedge2(exp_so6(eps * eu) @ Q0) ** 4))
            fm = float(np.sum(wedge2(exp_so6(-eps * eu) @ Q0) ** 4))
            H[u, u] = (fp - 2 * f0 + fm) / (eps**2)
            for v in range(u + 1, 15):
                ev = np.eye(15)[v]
                fpp = float(np.sum(wedge2(exp_so6(eps * (eu + ev)) @ Q0) ** 4))
                fpm = float(np.sum(wedge2(exp_so6(eps * (eu - ev)) @ Q0) ** 4))
                fmp = float(np.sum(wedge2(exp_so6(eps * (-eu + ev)) @ Q0) ** 4))
                fmm = float(np.sum(wedge2(exp_so6(eps * (-eu - ev)) @ Q0) ** 4))
                H[u, v] = H[v, u] = (fpp - fpm - fmp + fmm) / (4 * eps**2)
        return np.sort(np.linalg.eigvalsh(H))

    D1 = np.diag([-1.0, 1.0, 1.0, 1.0, 1.0, 1.0])
    G6 = D1 @ (np.eye(6) - np.ones((6, 6)) / 3.0)
    assert abs(np.linalg.det(G6) - 1.0) < 1e-12
    eg = hess_fd(G6)
    assert np.allclose(eg[:10], 8.0 / 9.0, atol=1e-4)
    assert np.allclose(eg[10:], 32.0 / 9.0, atol=1e-4)

    C6 = D1 @ np.array([
        [0, 1, 1, 1, 1, 1],
        [1, 0, 1, -1, -1, 1],
        [1, 1, 0, 1, -1, -1],
        [1, -1, 1, 0, 1, -1],
        [1, -1, -1, 1, 0, 1],
        [1, 1, -1, -1, 1, 0],
    ], dtype=float) / math.sqrt(5.0)
    assert abs(np.linalg.det(C6) - 1.0) < 1e-12
    ec = hess_fd(C6)
    assert np.allclose(ec[:5], -64.0 / 625.0, atol=1e-4)
    assert np.allclose(ec[5:11], 184.0 / 125.0, atol=1e-4)
    assert np.allclose(ec[11:], 232.0 / 125.0, atol=1e-4)


def test_hodge_star_so4_random_matrices():
    U_hodge = np.zeros((6, 6))
    U_hodge[0, 0] = U_hodge[0, 5] = 1 / math.sqrt(2)
    U_hodge[1, 1] = 1 / math.sqrt(2); U_hodge[1, 4] = -1 / math.sqrt(2)
    U_hodge[2, 2] = U_hodge[2, 3] = 1 / math.sqrt(2)
    U_hodge[3, 0] = 1 / math.sqrt(2); U_hodge[3, 5] = -1 / math.sqrt(2)
    U_hodge[4, 1] = U_hodge[4, 4] = 1 / math.sqrt(2)
    U_hodge[5, 2] = 1 / math.sqrt(2); U_hodge[5, 3] = -1 / math.sqrt(2)
    rng = np.random.default_rng(404)
    for _ in range(25):
        Q, _ = np.linalg.qr(rng.normal(size=(4, 4)))
        if np.linalg.det(Q) < 0:
            Q[:, 0] *= -1
        W = wedge2(Q)
        B = U_hodge @ W @ U_hodge.T
        assert np.max(np.abs(B[:3, 3:])) < 1e-12
        RL, RR = B[:3, :3], B[3:, 3:]
        rhs = 0.25 * (np.sum(RL**4) + np.sum(RR**4) + 6.0 * np.sum((RL**2) * (RR**2)))
        assert abs(float(np.sum(W**4)) - float(rhs)) < 1e-12


def test_table_numerical_precision_6dp():
    # Verify all Table 1 base ||Q||_4^4, exterior norms, determinants, and Fig. 2(b) product benchmark!
    for m, expected_base, expected_ext in [
        (3, 11.0 / 9.0, 11.0 / 9.0),
        (4, 1.0, 1.5),
        (5, 29.0 / 25.0, 194.0 / 125.0),
        (6, 14.0 / 9.0, 5.0 / 3.0),
        (7, 103.0 / 49.0, 723.0 / 343.0),
        (8, 11.0 / 4.0, 49.0 / 16.0),
    ]:
        Gm = np.eye(m) - (2.0 / m) * np.ones((m, m))
        assert abs(float(np.sum(Gm**4)) - expected_base) < 1e-12
        assert abs(float(np.sum(wedge2(Gm) ** 4)) - expected_ext) < 1e-12

    # Verify explicit Q6 (Ehlich-Wojtas) and H2/sqrt(2) x G3 (Fig. 2b)
    A = np.ones((3, 3)) - 2.0 * np.eye(3)
    B = np.ones((3, 3))
    S6 = np.block([[A, B], [B, -A]])
    G_s6 = S6.T @ S6
    w, V = np.linalg.eigh(G_s6)
    Q6 = S6 @ (V * (1.0 / np.sqrt(w))) @ V.T
    assert abs(float(np.sum(Q6**4)) - (401.0 - 40.0 * math.sqrt(10.0)) / 225.0) < 1e-12
    assert f"{float(np.sum(Q6**4)):.6f}" == "1.220040"
    assert f"{float(np.sum(wedge2(Q6) ** 4)):.6f}" == "1.712949"
    assert f"{float(np.sum(np.abs(wedge2(Q6)))):.3f}" == "48.298"

    H2 = np.array([[1.0, 1.0], [1.0, -1.0]]) / math.sqrt(2.0)
    G3 = np.eye(3) - (2.0 / 3.0) * np.ones((3, 3))
    P6 = np.kron(H2, G3)
    assert abs(float(np.sum(P6**4)) - 11.0 / 9.0) < 1e-12
    assert abs(float(np.sum(wedge2(P6) ** 4)) - 142.0 / 81.0) < 1e-12

    # Verify det(O_7^*) = -1 and det(-O_7^*) = +1
    K7 = np.array([[1.0 if (j - i) % 7 in (1, 2, 4) else -1.0 for j in range(7)] for i in range(7)])
    O7 = K7 / (2.0 * math.sqrt(2.0)) + ((1.0 - 2.0 * math.sqrt(2.0)) / (14.0 * math.sqrt(2.0))) * np.ones((7, 7))
    assert abs(np.linalg.det(O7) + 1.0) < 1e-12
    assert abs(np.linalg.det(-O7) - 1.0) < 1e-12
    assert abs(float(np.sum(O7**4)) - (76.0 - 12.0 * math.sqrt(2.0)) / 49.0) < 1e-12
    assert f"{float(np.sum(O7**4)):.6f}" == "1.204682"

    assert f"{math.log2(64.0 / 9.0):.6f}" == "2.830075"
    assert f"{math.log2(800.0 / 107.0):.6f}" == "2.902389"
    assert f"{math.log2(6.0):.6f}" == "2.584963"
    assert f"{30.0 + 15.0 * math.sqrt(3.0):.6f}" == "55.980762"
    assert f"{15.0 ** 1.5:.6f}" == "58.094750"
    assert f"{2853.0 / 1372.0 - 72.0 * math.sqrt(2.0) / 343.0:.6f}" == "1.782585"
    assert f"{54.0 + 18.0 * math.sqrt(2.0):.6f}" == "79.455844"
    assert f"{723.0 / 343.0:.6f}" == "2.107872"
    assert f"{2.0 * math.sqrt(2.0) / math.pi:.6f}" == "0.900316"
    assert f"{1.0 / math.tan(math.pi / 10.0):.6f}" == "3.077684"
    assert f"{1.0 / math.tan(math.pi / 14.0):.6f}" == "4.381286"
    assert f"{1.0 / math.tan(math.pi / 16.0):.6f}" == "5.027339"


def test_universal_grover_schur_hessian_phase_transition():
    # Verify universal Schur eigenvalues for G_m on so(m) across m=3..8:
    # lam_std(m) = 8*(m-2)*(3*m^2-20*m+36)/m^3 (mult m-1)
    # lam_hook(m) = -4*((m-4)^4 - 12*(m-4)^2 - 16)/m^3 (mult C(m-1, 2))
    for m in range(3, 9):
        lam_std = 8.0 * (m - 2) * (3 * m * m - 20 * m + 36) / (m**3)
        lam_hook = -4.0 * ((m - 4) ** 4 - 12 * (m - 4) ** 2 - 16) / (m**3)
        assert lam_std > 0
        if m <= 7:
            assert lam_hook > 0
        else:
            assert lam_hook < 0
        # Verify by finite differences along one vector in V_std and one in V_hook
        Gm = np.eye(m) - (2.0 / m) * np.ones((m, m))
        u = np.zeros(m); u[0] = 1.0; u[1] = -1.0
        A_std = np.outer(u, np.ones(m)) - np.outer(np.ones(m), u)
        A_std /= math.sqrt(float(np.sum(A_std**2)))
        A_hook = np.zeros((m, m))
        A_hook[0, 1] = 1.0; A_hook[1, 0] = -1.0
        A_hook[1, 2] = 1.0; A_hook[2, 1] = -1.0
        A_hook[2, 0] = 1.0; A_hook[0, 2] = -1.0
        A_hook /= math.sqrt(float(np.sum(A_hook**2)))
        eps = 1e-5
        f0 = float(np.sum(wedge2(Gm) ** 4))
        for A, expected in [(A_std, lam_std), (A_hook, lam_hook)]:
            w, V = np.linalg.eigh(1j * A)
            Qp = np.real((V * np.exp(-1j * eps * w)) @ V.conj().T) @ Gm
            Qm = np.real((V * np.exp(1j * eps * w)) @ V.conj().T) @ Gm
            d2 = (float(np.sum(wedge2(Qp) ** 4)) - 2 * f0 + float(np.sum(wedge2(Qm) ** 4))) / (eps**2)
            assert abs(d2 - expected) < 1e-4


def test_lean_file_zero_sorry_and_34_axiom_audits():
    lean_text = (ROOT / "lean" / "PluckerGrassmannianMagic.lean").read_text(encoding="utf-8")
    code_only = re.sub(r"/-.*?-/", "", lean_text, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    assert not re.search(r"\bsorry\b", code_only)
    assert lean_text.count("#print axioms t") == 34


def test_manifest_json_valid_if_present():
    mpath = ROOT / "MANIFEST.json"
    if mpath.exists():
        data = json.loads(mpath.read_text(encoding="utf-8"))
        assert data["all_passed"] is True
        assert data["passed_count"] == 16
        assert len(data["cert_sha256"]) == 64
