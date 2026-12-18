-- Prove2me | Theorems.hex_43.hex_8a.Thm_RiskBasedADL_factor_waterfilling_multi_asset
-- name    : RiskBasedADL.factor_waterfilling_multi_asset
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:08.141248+00:00
-- url     : https://prove2.me/theorems/438a1120-b4c5-5167-bd90-3cef6948f524
-- title:
--   Theorem 3.10 — factor water-filling for multi-asset ADL under connected partial deleveraging
-- statement:
--   Under Assumptions 3.1, 3.2 and 3.6, suppose $v^k\ne0$ whenever $Q^k\ne0$, and some optimal allocation of (15) satisfies connected partial deleveraging (Definition B.7). Then clipped water-filling on factor leverage is implementable and optimal, as in Theorem 3.9. For every solution $\eta^\star$ of the budget equation (30), some $x^\star\in X$ has $\ell^{(v)}_i(x^\star_i)=\ell^\star_i(\eta^\star)$ for all $i$, and this $x^\star$ is optimal for (15).
--
--   Differences from the source:
--   - reading: "Q and the accounts being delevered satisfy the connected partial deleveraging condition detailed in Appendix B.6" → some optimal allocation of (15) satisfies Definition B.7; reason: Definition B.7 is a property of an optimal allocation; this is the hypothesis of Proposition B.8, which the theorem rests on
--   - reading: "implementable and optimal … as in Theorem 3.9" → for every solution η⋆ of (30), some x⋆ ∈ X realizes ℓ⋆ᵢ(η⋆) for all i and is optimal; reason: the conclusion of Theorem 3.9; the targets ℓ⋆ᵢ(η⋆) agree for all solutions of (30), because each ℓ⋆ᵢ is nondecreasing and Eᵢ > 0
--   - reading: "G(x⋆) connected" → any two vertices of K_int are joined by a path (empty K_int allowed); reason: as in Proposition B.8
--   - encoding: Assumptions 3.1–3.6 (standing in Section 3.4) → Assumptions 3.1, 3.2, 3.6; 3.3 not stated separately; reason: 3.3 (p_T integrable) follows from 3.6 (p_T = pτ + ϵv, E|ϵ| < ∞); no instance changes
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Theorem 3.10, p. 26

import Mathlib
import Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset
import Definitions.hex_92.hex_89.Def_RiskBasedADL_SingleFactor

open MeasureTheory

namespace RiskBasedADL

/-- **Theorem 3.10** (Factor water-filling for multi-asset ADL; arXiv:2603.15963v2, Theorem 3.10, p. 26, with
Definition B.7, p. 70). Suppose `vᵏ ≠ 0` unless `Qᵏ = 0`, and that `Q` and the accounts being
delevered satisfy the connected partial deleveraging condition: some optimal allocation of (15)
satisfies Definition B.7. Then clipped water-filling on factor leverage is again implementable and
optimal for (15), as in Theorem 3.9: for every solution `η⋆` of the budget equation (30) there is
`x⋆ ∈ X` with `ℓ^(v)_i(x⋆ᵢ) = ℓ⋆ᵢ(η⋆)` for all `i`, and `x⋆` is optimal for (15).

**Formalization Note** The hypothesis "Q and the accounts being delevered satisfy the connected
partial deleveraging condition" is read through Definition B.7, which is a property of an optimal
allocation. Connectedness is `CoverConnected` (empty `K_int` allowed). Assumptions 3.1, 3.2 and 3.6 are the standing assumptions of Section 3.4 / Appendix B.6
("Assumptions 3.1–3.6"); Assumption 3.3 is implied by 3.6 (`p_T = pτ + ϵ v` with `E|ϵ| < ∞`). -/
theorem factor_waterfilling_multi_asset {n d : ℕ} (M : MultiAssetModel n d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)
    (h31 : M.Assumption31) (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (hvQ : ∀ k, M.Q k ≠ 0 → v k ≠ 0) (hcpd : ∃ x, M.IsOptimal P pT x ∧ M.CPD v x) :
    ∀ η : ℝ, M.BudgetEq P ϵ v η → ∃ xs ∈ M.feasible,
      (∀ i, M.factorLev v i (xs i) = M.ellStar P ϵ v i η) ∧ M.IsOptimal P pT xs := by sorry

end RiskBasedADL
