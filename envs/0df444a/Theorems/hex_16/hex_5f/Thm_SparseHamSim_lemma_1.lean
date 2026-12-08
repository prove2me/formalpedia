-- Prove2me | Theorems.hex_16.hex_5f.Thm_SparseHamSim_lemma_1
-- name    : SparseHamSim.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:53:55.717336+00:00
-- url     : https://prove2.me/theorems/165f7d66-9bbd-5838-9342-6289428bde2c
-- title:
--   Lemma 1 (corrected: ‖H_j‖ ≤ ‖H‖ explicit) — error of $r$ steps of the order-$2k$ Suzuki integrator
-- statement:
--   Let $H=H_1+\dots+H_m$ with every $H_j$ Hermitian and $\|H_j\|\le\|H\|$. Let $k\ge1$ and $r\ge1$ be integers, $t$ real and $\tau=\|H\|\,|t|$. If
--   $$4m5^{k-1}\tau/r\le1,\qquad (16/3)(2\times5^{k-1}m\tau)^{2k+1}/r^{2k}\le1 \tag{6}$$
--   then
--   $$\Big\|\exp\Big(-it\sum_{j=1}^m H_j\Big)-[S_{2k}(-it/r)]^r\Big\|\le 5(2\times5^{k-1}m\tau)^{2k+1}/r^{2k}. \tag{5}$$
--
--   Differences from the source:
--   - correction: Lemma 1 (and Theorem 1, Eq. (2) through it) state no relation between the H_j and H; the proof on p. 3 uses 'Each H_j satisfies ‖H_j‖ ≤ ‖H‖ [5]' → explicit hypothesis ∀ j, opNorm (H j) ≤ opNorm (∑ j, H j); reason: without it Lemma 1 is false: H_1 = Mσ_x, H_2 = −Mσ_x + δσ_z has ‖H‖ = δ; at M = 10, δ = 0.01, t = 1, k = r = 1 conditions (6) hold (0.08 and 0.00034) but the error is 0.0105 > 0.00032, the bound (S_2 error of order M²δt³ against a bound of order δ³t³); excluded cases: decompositions with some ‖H_j‖ > ‖H‖ (the 1-sparse pieces of a sparse H, the paper's application, all satisfy it); Theorem 1 and Eq. (2) also fail directly without it (H_1 = Mσ_x, H_2 = −Mσ_x + σ_z with M large; every product within the bound is close to an x-rotation; DISPROOF.md §2–3)
--   - generalization: τ = ‖H‖t with t a (nonnegative) evolution time → τ = ‖H‖|t| for every real t; reason: for t ≥ 0 it is the printed statement; for t < 0 the printed right side (an odd power of τ) is negative, and the |t| form is the symmetric statement (S_2k(−λ) = S_2k(λ)^{-1})
--   - encoding: r intervals → r : ℕ with 1 ≤ r; reason: r = 0 makes 4m5^{k−1}τ/r and the bound divisions by zero; only undefined cases are excluded
--   - encoding: Hamiltonians on a finite-dimensional Hilbert space, operator norm → Hermitian matrices indexed by a finite type ι, opNorm = norm of Matrix.toEuclideanCLM (spectral norm); reason: Lean convention; same instances (any dimension)
-- source:
--   Berry, Ahokas, Cleve, Sanders, Efficient quantum algorithms for simulating sparse Hamiltonians, arXiv:quant-ph/0508139v2, Lemma 1, p. 3

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_e8.hex_e3.Def_SparseHamSim_ProductFormula

namespace SparseHamSim

open Matrix

/-- **Lemma 1** (arXiv:quant-ph/0508139v2, Lemma 1, p. 3). Let `H = H_1 + ⋯ + H_m` with every
`H_j` Hermitian and `‖H_j‖ ≤ ‖H‖` (operator norm), let `k ≥ 1` and `r ≥ 1` be integers, `t` real
and `τ = ‖H‖ |t|`. If
`4m5^{k−1}τ/r ≤ 1` and `(16/3)(2·5^{k−1}mτ)^{2k+1}/r^{2k} ≤ 1` (conditions (6)), then
`‖exp(−it ∑_j H_j) − [S_2k(−it/r)]^r‖ ≤ 5(2·5^{k−1}mτ)^{2k+1}/r^{2k}` (Eq. (5)), where
`[S_2k(−it/r)]^r` is the product of the explicit factor list `suzukiSteps m k r t`. -/
theorem lemma_1 {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) (H : Fin m → Matrix ι ι ℂ)
    (hHerm : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, opNorm (H j) ≤ opNorm (∑ j, H j))
    (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (t τ : ℝ) (hτ : τ = opNorm (∑ j, H j) * |t|)
    (h6a : 4 * (m : ℝ) * 5 ^ (k - 1) * τ / r ≤ 1)
    (h6b : (16 / 3 : ℝ) * (2 * 5 ^ (k - 1) * (m : ℝ) * τ) ^ (2 * k + 1) / (r : ℝ) ^ (2 * k) ≤ 1) :
    opNorm (evol (∑ j, H j) t - pfUnitary H (suzukiSteps m k r t)) ≤
      5 * (2 * 5 ^ (k - 1) * (m : ℝ) * τ) ^ (2 * k + 1) / (r : ℝ) ^ (2 * k) := by sorry

end SparseHamSim
