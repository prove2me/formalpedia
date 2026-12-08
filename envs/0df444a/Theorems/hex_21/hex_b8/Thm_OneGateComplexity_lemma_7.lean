-- Prove2me | Theorems.hex_21.hex_b8.Thm_OneGateComplexity_lemma_7
-- name    : OneGateComplexity.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:55.915305+00:00
-- url     : https://prove2.me/theorems/21b8d02c-fe29-563f-a4e4-457e9adbf597
-- title:
--   Lemma 7 — second selector: $S_T\preceq16(1+\tilde B)I$ and $\mathbb P[K<T_{\mathrm{act}}/4]\le(T_{\mathrm{act}}/(2D))^{R/2}+e^{-T_{\mathrm{act}}/16}$
-- statement:
--   Block model with $R\ge1$ blocks, a choice of $P_e$ and the two-test selector with $\lambda=\alpha n$.
--
--   1. (4.19) For every $\alpha>0$ and every $C_{\mathrm{mix}}$, on every gate path, $S_T\preceq B\,I_{\mathfrak g_n}$ with $B=16(1+\tilde B)$, $\tilde B=128+\frac{\log D}{\lambda}$ (4.18).
--   2. (4.20) If $C_{\mathrm{mix}}$ satisfies (4.10), there is an absolute $\alpha_0>0$ such that for $0<\alpha\le\alpha_0$, with $K=\sum_ja_j$,
--   $$\mathbb P\Big[K<\frac{T_{\mathrm{act}}}4\Big]\le\Big(\frac{T_{\mathrm{act}}}{2D}\Big)^{R/2}+e^{-T_{\mathrm{act}}/16}.$$
--
--   Differences from the source:
--   - generalization: (4.19) for the selector of Section 4.2 with the paper's small α and C_mix of Lemma 4 → (4.19) for every α > 0 and every C_mix ∈ ℕ; reason: the proof of (4.19) uses only the first test (Φ(H_T) ≤ 128) and the positivity of 16(I + H) − S, valid for any α > 0 and any block lengths; the source case is included
--   - reading: B = 16(1 + B̃) = O(1) → the explicit B = 16(1 + (128 + log D/(αn))); reason: (4.18) defines B̃ = 128 + log D/λ; B = O(1) because log D ≤ 2n log 2
--   - reading: λ = αn with α > 0 sufficiently small (absolute) → ∃ α₀ > 0 ∀ α ∈ (0, α₀]; reason: standard reading of 'sufficiently small'; α₀ is uniform in n, R, r and the choice of P_e
--   - generalization: C_mix the constant of Lemma 4 → every C_mix ∈ ℕ satisfying (4.10) (hypothesis MixingBound C_mix); reason: the proof uses Lemma 4 only through (4.10); Lemma 4's constant is one such C_mix, so the source statement is a special case
--   - reading: R = T/(m + d), first assumed to be an integer ≥ 1 (p. 10) → R : ℕ with 1 ≤ R and T = (m + d)R gates; reason: Section 4's standing assumption for Lemmas 5–7
--   - encoding: a fixed weight-two Pauli P_e on each pair e (e.g. Z⊗Z) → an arbitrary choice pe : PairPauliChoice n, universally quantified; reason: the paper fixes any such choice; the statement holds for each
--   - encoding: operators on the real Hilbert space g_n, Loewner order ⪯, |X⟩⟨X|, I_{g_n}, Tr → real D×D matrices GOp n in the orthonormal Pauli basis p°_n of g_n; A ⪯ B as (B − A).PosSemidef; |X⟩⟨X| = vecMulVec (coord X) (coord X); I = 1; Tr = Matrix.trace; reason: eq. (2.1): p°_n is an orthonormal basis of g_n, so the coordinate map is an isometry; same instances
--   - encoding: n qubits with at least one pair (n ≥ 2 implicit) → every n : ℕ; reason: for n ≤ 1 there is no pair of qubits, the one-gate law is the zero measure and the claim holds trivially for T ≥ 1; no instance of the source is changed
--   - encoding: P[event] → Measure.real of the event under the product law of the path; reason: Lean convention; the paper's probability space is the product of the one-step laws
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Lemma 7, p. 17

import Mathlib
import Definitions.hex_5a.hex_c6.Def_OneGateComplexity_Selector

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Lemma 7 (arXiv:2609.17457v1, p. 17). After the selection algorithm (block model, `R ≥ 1`,
`λ = αn`):
(4.19) on every gate path `S_T ⪯ B I_{g_n}` with `B = 16(1 + B̃)`, `B̃ = 128 + (log D)/λ` (4.18)
(stated for every `α > 0` and every `C_mix`);
(4.20) for `C_mix` satisfying (4.10) and `α > 0` sufficiently small,
`P[K < T_act/4] ≤ (T_act/(2D))^{R/2} + e^{−T_act/16}`, `K = Σ_j a_j`. -/
theorem lemma_7 :
    (∀ α : ℝ, 0 < α → ∀ (Cmix n R : ℕ) (pe : PairPauliChoice n), 1 ≤ R →
      ∀ ω : Fin (blockT Cmix n R) → Gate n,
        loewnerLE (ST Cmix R α pe ω)
          ((16 * (1 + (128 + Real.log (Ddim n : ℝ) / (α * n)))) • (1 : GOp n))) ∧
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ Cmix : ℕ, MixingBound Cmix → ∀ α : ℝ, 0 < α → α ≤ α₀ →
      ∀ (n R : ℕ) (pe : PairPauliChoice n), 1 ≤ R →
        (circuitLaw n (blockT Cmix n R)).real
            {ω | (Ksel Cmix R α pe ω : ℝ) < (Tact n R : ℝ) / 4} ≤
          ((Tact n R : ℝ) / (2 * (Ddim n : ℝ))) ^ ((R : ℝ) / 2) +
            Real.exp (-(Tact n R : ℝ) / 16) := by sorry

end OneGateComplexity
