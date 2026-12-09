-- Prove2me | Theorems.hex_28.hex_f1.Thm_Renaud2019_Parisian_negative_initial
-- name    : Renaud2019.Parisian.negative_initial
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T20:00:29.706295+00:00
-- url     : https://prove2.me/theorems/28f1f48b-2a23-5830-a3a6-17a64ca78d8c
-- title:
--   Section 2 (1): recovery from negative initial reserves
-- statement:
--   The optimal value and the value of every fixed reflecting barrier from a negative starting reserve are the corresponding values at zero multiplied by the discounted probability of recovery before the exponential distress clock expires. For arbitrary nonstationary strategy families the paper's identity requires restart consistency; this target states it for the optimum and stationary barrier policies.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Equation (1), Appendix A.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem negative_initial {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W) :
    (∀ x < 0, optimalValue L p q x =
      ENNReal.ofReal (Real.exp (phi L (p+q)*x))*optimalValue L p q 0) ∧
    ∀ b ≥ 0, ∀ x < 0, actualBarrierValue L p q b x =
      ENNReal.ofReal (Real.exp (phi L (p+q)*x))*actualBarrierValue L p q b 0 := by
  sorry

end Renaud2019.Parisian
