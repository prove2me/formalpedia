-- Prove2me | Theorems.hex_25.hex_d6.Thm_IndistCorr_proposition_5_1_prime
-- name    : IndistCorr.proposition_5_1_prime
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:14.38902+00:00
-- url     : https://prove2.me/theorems/25d691a5-cbf1-5153-a858-271432184201
-- title:
--   Proposition 5.1' (corrected: Slater number exactly $k$, $k\ge2$): $\rho_k=(1-p)\rho_{k-1}+p\delta$ with $\delta$ a bosonic $k$-edge state of Slater number $\ge k$
-- statement:
--   Let $k\ge2$ and let $\rho$ be a bosonic state of Slater number $k$ ($\rho\in Sl_k\setminus Sl_{k-1}$). Then
--   $$\rho=(1-p)\rho_{k-1}+p\,\delta,\qquad1\ge p>0,\qquad(85)$$
--   for some $\rho_{k-1}\in Sl_{k-1}$ and some bosonic $k$-edge state $\delta$ of Slater number $\ge k$ ($\delta\notin Sl_{k-1}$).
--
--   Differences from the source:
--   - correction: "Any bosonic state of class k" (ρ ∈ Sl_k), k unrestricted → ρ ∈ Sl_k \ Sl_{k−1} (Slater number exactly k) and k ≥ 2; reason: for ρ ∈ Sl_{k−1} the claim fails: ρ = |e,e⟩⟨e,e| with k = 2 is pure, so ρ = (1 − p)σ + pδ with p > 0 forces δ = ρ ∈ Sl₁, contradicting "Slater number ≥ k"; for k = 1 the class Sl₀ is empty; the page's construction (subtracting rank-<k projectors) presupposes ρ ∉ Sl_{k−1} (DISPROOF.md)
--   - encoding: |ψ_{<k}⟩, R(δ), operators acting in S(ℂ^K⊗ℂ^K) → IsLtVecB (normalized symmetric vector of Slater rank < k), rangeOp, operators supported on the symmetric subspace (first quantization); reason: the paper's objects (Definitions 5.2', 5.3'); same instances
-- source:
--   K. Eckert, J. Schliemann, D. Bruß, M. Lewenstein, Quantum Correlations in Systems of Indistinguishable Particles, arXiv:quant-ph/0203060v1, Proposition 5.1', p. 31 (PDF 31)

import Mathlib
import Definitions.hex_d7.hex_ea.Def_IndistCorr_Basic
import Definitions.hex_08.hex_5f.Def_IndistCorr_MixedStates

namespace IndistCorr

open Matrix
open scoped ComplexOrder Kronecker

/-- **Proposition 5.1'** (arXiv:quant-ph/0203060v1, p. 31; corrected: Slater number exactly `k`,
`k ≥ 2`). Every bosonic state `ρ` of Slater number `k` (`ρ ∈ Sl_k \ Sl_{k−1}`) can be written as
`ρ = (1 − p) ρ_{k−1} + p δ` with `1 ≥ p > 0`, `ρ_{k−1} ∈ Sl_{k−1}` and `δ` a bosonic `k`-edge state
of Slater number `≥ k` (85). -/
theorem proposition_5_1_prime (K k : ℕ) (hk : 2 ≤ k)
    (ρ : Matrix (Fin K × Fin K) (Fin K × Fin K) ℂ) (hρk : ρ ∈ SlB K k) (hρ : ρ ∉ SlB K (k - 1)) :
    ∃ σ ∈ SlB K (k - 1), ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      ∃ δ, IsEdgeB K k δ ∧ δ ∉ SlB K (k - 1) ∧
        ρ = (((1 - p : ℝ)) : ℂ) • σ + (p : ℂ) • δ := by sorry

end IndistCorr
