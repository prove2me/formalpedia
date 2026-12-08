-- Prove2me | Theorems.hex_34.hex_39.Thm_SparseHamSim_theorem_1
-- name    : SparseHamSim.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:53:54.901484+00:00
-- url     : https://prove2.me/theorems/3439d3fa-f240-5e2f-a493-1984b7f738f9
-- title:
--   Theorem 1 (corrected: ‖H_j‖ ≤ ‖H‖ explicit) — $N_{\exp}\le 2m5^{2k}(m\tau)^{1+1/2k}/\epsilon^{1/2k}$
-- statement:
--   Let $H=H_1+\dots+H_m$ with every $H_j$ Hermitian and $\|H_j\|\le\|H\|$, let $k$ be a positive integer, $t$ real and $\tau=\|H\|t$. If $\epsilon\le1\le2m5^{k-1}\tau$, then $e^{-iHt}$ can be simulated by a sequence of exponentials $e^{-iH_jt'}$ with maximum trace-distance error at most $\epsilon$ over all input pure states, using
--   $$N_{\exp}\le 2m5^{2k}(m\tau)^{1+1/2k}/\epsilon^{1/2k} \tag{1}$$
--   exponentials.
--
--   Differences from the source:
--   - correction: Lemma 1 (and Theorem 1, Eq. (2) through it) state no relation between the H_j and H; the proof on p. 3 uses 'Each H_j satisfies ‖H_j‖ ≤ ‖H‖ [5]' → explicit hypothesis ∀ j, opNorm (H j) ≤ opNorm (∑ j, H j); reason: without it Lemma 1 is false: H_1 = Mσ_x, H_2 = −Mσ_x + δσ_z has ‖H‖ = δ; at M = 10, δ = 0.01, t = 1, k = r = 1 conditions (6) hold (0.08 and 0.00034) but the error is 0.0105 > 0.00032, the bound (S_2 error of order M²δt³ against a bound of order δ³t³); excluded cases: decompositions with some ‖H_j‖ > ‖H‖ (the 1-sparse pieces of a sparse H, the paper's application, all satisfy it); Theorem 1 and Eq. (2) also fail directly without it (H_1 = Mσ_x, H_2 = −Mσ_x + σ_z with M large; every product within the bound is close to an x-rotation; DISPROOF.md §2–3)
--   - encoding: ε ≤ 1 (ε a permissible error) → 0 < ε ∧ ε ≤ 1; reason: the bound divides by ε^{1/2k} (resp. takes ln(mτ/ε)); ε ≤ 0 leaves it undefined, so 0 < ε only excludes undefined cases
--   - encoding: 'N_exp is bounded by B' with the maximum trace-distance error ≤ ε → ∃ list L of (j_l, t_l) with L.length ≤ B and, for every unit vector ψ, traceDist (UψψU†) (e^{−iHt}ψψ†e^{iHt}) ≤ ε; reason: N_exp is the number of exponentials of the sequence (Problem 1, p. 1); the maximum over pure states is ≤ ε iff every pure state is
--   - encoding: Hamiltonians on a finite-dimensional Hilbert space, operator norm → Hermitian matrices indexed by a finite type ι, opNorm = norm of Matrix.toEuclideanCLM (spectral norm); reason: Lean convention; same instances (any dimension)
-- source:
--   Berry, Ahokas, Cleve, Sanders, Efficient quantum algorithms for simulating sparse Hamiltonians, arXiv:quant-ph/0508139v2, Theorem 1, p. 1

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_e8.hex_e3.Def_SparseHamSim_ProductFormula

namespace SparseHamSim

open Matrix

/-- **Theorem 1** (arXiv:quant-ph/0508139v2, Theorem 1, p. 1). Let `H = H_1 + ⋯ + H_m` with
every `H_j` Hermitian on a finite-dimensional space and `‖H_j‖ ≤ ‖H‖`, let `k` be a positive
integer, `t` real, `τ = ‖H‖t`, and `0 < ε ≤ 1 ≤ 2m5^{k−1}τ`. Then there is a sequence of
`N_exp` exponentials `e^{−iH_{j_l}t_l}` with
`N_exp ≤ 2m5^{2k}(mτ)^{1+1/2k}/ε^{1/2k}` (Eq. (1)) whose product `U` simulates `e^{−iHt}` with
maximum trace-distance error at most `ε`: for every unit vector `ψ`,
`D(Uψψ†U†, e^{−iHt}ψψ†e^{iHt}) ≤ ε`. -/
theorem theorem_1 {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) (H : Fin m → Matrix ι ι ℂ)
    (hHerm : ∀ j, (H j).IsHermitian) (hnorm : ∀ j, opNorm (H j) ≤ opNorm (∑ j, H j))
    (k : ℕ) (hk : 1 ≤ k) (ε t τ : ℝ) (hτ : τ = opNorm (∑ j, H j) * t)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hτ1 : 1 ≤ 2 * (m : ℝ) * 5 ^ (k - 1) * τ) :
    ∃ L : List (Fin m × ℝ),
      (L.length : ℝ) ≤
        2 * (m : ℝ) * 5 ^ (2 * k) * ((m : ℝ) * τ) ^ (1 + 1 / (2 * (k : ℝ))) /
          ε ^ (1 / (2 * (k : ℝ))) ∧
      ∀ ψ : ι → ℂ, IsUnitVec ψ →
        traceDist (pureState (pfUnitary H L *ᵥ ψ)) (pureState (evol (∑ j, H j) t *ᵥ ψ)) ≤ ε := by sorry

end SparseHamSim
