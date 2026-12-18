-- Prove2me | Theorems.hex_10.hex_89.Thm_RiskBasedADL_factor_waterfilling_verification
-- name    : RiskBasedADL.factor_waterfilling_verification
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:13.771342+00:00
-- url     : https://prove2.me/theorems/10890345-3771-55f2-a757-b1f25d817445
-- title:
--   Theorem 3.8 — verification theorem for clipped factor water-filling
-- statement:
--   Under Assumptions 3.1, 3.2 and 3.6, let $\ell^\star_i(\eta)$ minimize $\psi(z)-\eta z$ over $[\underline\ell_i,\bar\ell_i]=\ell^{(v)}_i(Y_i)$ (28).
--   1. For every $\eta$ the minimizer is unique, and $\eta\mapsto\ell^\star_i(\eta)$ is continuous and nondecreasing.
--   2. The clipped water-filling rule (29) holds: $\ell^\star_i(\eta)=\underline\ell_i$ if $\eta\le\psi'(\underline\ell_i)$; $\ell^\star_i(\eta)=(\psi')^{-1}(\eta)$ if $\psi'(\underline\ell_i)<\eta<\psi'(\bar\ell_i)$; and $\ell^\star_i(\eta)=\bar\ell_i$ if $\eta\ge\psi'(\bar\ell_i)$.
--   3. Some $\eta^\star$ solves the budget equation $\sum_iE_i\ell^\star_i(\eta^\star)=v^\top(\sum_iq_i-Q)$ (30). For any such $\eta^\star$, every $x^\star\in X$ with $\ell^{(v)}_i(x^\star_i)=\ell^\star_i(\eta^\star)$ for all $i$ is optimal for (15).
--
--   Differences from the source:
--   - encoding: ℓ⋆ᵢ(η) = (ψ′)⁻¹(η) in the middle case of (29) → ψ′(ℓ⋆ᵢ(η)) = η; reason: ψ′ is strictly increasing (Proposition B.2), so this equation determines ℓ⋆ᵢ(η)
--   - encoding: ℓ⋆ᵢ(η) ∈ argmin (28) → ℓ⋆ᵢ(η) := inf of the argmin set, with (i) stating that the argmin set is {ℓ⋆ᵢ(η)}; reason: the same object once the minimizer is unique
--   - encoding: Assumptions 3.1–3.6 (standing in Section 3.4) → Assumptions 3.1, 3.2, 3.6; 3.3 not stated separately; reason: 3.3 (p_T integrable) follows from 3.6 (p_T = pτ + ϵv, E|ϵ| < ∞); no instance changes
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Theorem 3.8, p. 24

import Mathlib
import Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset
import Definitions.hex_92.hex_89.Def_RiskBasedADL_SingleFactor

open MeasureTheory

namespace RiskBasedADL

/-- **Theorem 3.8** (Verification theorem for factor water-filling; arXiv:2603.15963v2, Theorem 3.8, pp. 24–25). For
`η ∈ ℝ` let `ℓ⋆ᵢ(η) ∈ argmin_{z ∈ [ℓ_i, ℓ̄_i]} {ψ(z) − η z}` (28). (i) The minimizer is unique
for every `η`, and `η ↦ ℓ⋆ᵢ(η)` is continuous and nondecreasing. (ii) The clipped water-filling
rule (29): `ℓ⋆ᵢ(η) = ℓ_i` if `η ≤ ψ'(ℓ_i)`, `(ψ')⁻¹(η)` if `ψ'(ℓ_i) < η < ψ'(ℓ̄_i)`, `ℓ̄_i` if
`η ≥ ψ'(ℓ̄_i)` (`ℓ_i` the lower and `ℓ̄_i` the upper end of `ℓ^(v)_i(Yᵢ)`). (iii) Some `η⋆`
solves the budget equation `∑ᵢ Eᵢ ℓ⋆ᵢ(η⋆) = vᵀ(∑ᵢ qᵢ − Q)` (30). Given such `η⋆`, if some
`x⋆ ∈ X` has `ℓ^(v)_i(x⋆ᵢ) = ℓ⋆ᵢ(η⋆)` for all `i`, then `x⋆` is optimal for (15).

**Formalization Note** In (ii) the middle case `ℓ⋆ᵢ(η) = (ψ')⁻¹(η)` is written `ψ'(ℓ⋆ᵢ(η)) = η`;
`ψ'` is strictly increasing (Proposition B.2), so this determines `ℓ⋆ᵢ(η)`. Assumptions 3.1, 3.2 and 3.6 are the standing assumptions of Section 3.4 / Appendix B.6
("Assumptions 3.1–3.6"); Assumption 3.3 is implied by 3.6 (`p_T = pτ + ϵ v` with `E|ϵ| < ∞`). -/
theorem factor_waterfilling_verification {n d : ℕ} (M : MultiAssetModel n d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)
    (h31 : M.Assumption31) (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT) :
    (∀ i η, M.ellStar P ϵ v i η ∈ M.targetSet P ϵ v i η ∧
      ∀ z ∈ M.targetSet P ϵ v i η, z = M.ellStar P ϵ v i η) ∧
    (∀ i, Continuous (M.ellStar P ϵ v i) ∧ Monotone (M.ellStar P ϵ v i)) ∧
    (∀ i η,
      (η ≤ deriv (psi P ϵ) (M.levLo v i) → M.ellStar P ϵ v i η = M.levLo v i) ∧
      (deriv (psi P ϵ) (M.levLo v i) < η ∧ η < deriv (psi P ϵ) (M.levHi v i) →
        deriv (psi P ϵ) (M.ellStar P ϵ v i η) = η) ∧
      (deriv (psi P ϵ) (M.levHi v i) ≤ η → M.ellStar P ϵ v i η = M.levHi v i)) ∧
    (∃ η, M.BudgetEq P ϵ v η) ∧
    ∀ η, M.BudgetEq P ϵ v η → ∀ xs ∈ M.feasible,
      (∀ i, M.factorLev v i (xs i) = M.ellStar P ϵ v i η) → M.IsOptimal P pT xs := by sorry

end RiskBasedADL
