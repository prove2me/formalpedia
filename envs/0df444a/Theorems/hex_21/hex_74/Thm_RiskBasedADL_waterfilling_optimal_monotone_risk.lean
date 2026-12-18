-- Prove2me | Theorems.hex_21.hex_74.Thm_RiskBasedADL_waterfilling_optimal_monotone_risk
-- name    : RiskBasedADL.waterfilling_optimal_monotone_risk
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:13.879457+00:00
-- url     : https://prove2.me/theorems/217446d2-33a7-5380-96e8-7894a031868d
-- title:
--   Proposition 2.18 — water-filling is optimal for every monotone risk measure
-- statement:
--   Under Assumptions 2.1–2.3, let $t^\star$ be the root of (8) and $x^\star=y(t^\star)$ the water-filling allocation. Let $\rho$ be any monotone risk measure: extended-real valued, with $\rho(Z_1)\le\rho(Z_2)$ whenever $Z_1\le Z_2$ a.s. for integrable $Z_1,Z_2$. Then $x^\star\in X$ and $\rho(L(x^\star,p_T))\le\rho(L(y,p_T))$ for every $y\in X$.
--
--   Differences from the source:
--   - encoding: ρ extended-real valued on integrable random variables (footnote 5) → ρ : (Ω → ℝ) → EReal, monotonicity required only between integrable arguments; reason: values of ρ off the integrable class are unconstrained and never used
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Proposition 2.18, p. 16

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset
import Definitions.hex_f7.hex_56.Def_RiskBasedADL_PriceModel
import Definitions.hex_16.hex_40.Def_RiskBasedADL_CVaR

open MeasureTheory

namespace RiskBasedADL

/-- **Proposition 2.18** (arXiv:2603.15963v2, Proposition 2.18, p. 16). Under Assumptions 2.1–2.3 the water-filling
allocation `x⋆ = y(t⋆)` (`t⋆` the root of (8), `G(t⋆) = Q`) is optimal for (10) whenever `ρ` is a
monotone risk measure (Definition 2.17; extended-real valued on integrable random variables,
footnote 5). -/
theorem waterfilling_optimal_monotone_risk {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (pT : Ω → ℝ)
    (h23 : Assumption23 P M.pτ pT) (ρ : (Ω → ℝ) → EReal) (hρ : IsMonotoneRiskMeasure P ρ)
    (tstar : ℝ) (hG : M.G tstar = M.Q) :
    M.SolvesRisk ρ pT (M.yCap tstar) := by sorry

end RiskBasedADL
