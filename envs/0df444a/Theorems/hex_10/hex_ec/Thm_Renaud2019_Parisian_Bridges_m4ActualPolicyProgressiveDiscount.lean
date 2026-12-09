-- Prove2me | Theorems.hex_10.hex_ec.Thm_Renaud2019_Parisian_Bridges_m4ActualPolicyProgressiveDiscount
-- name    : Renaud2019.Parisian.Bridges.m4ActualPolicyProgressiveDiscount
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:10:08.213144+00:00
-- url     : https://prove2.me/theorems/10ec8413-22e0-5ddc-a3da-2d5b678339d5
-- title:
--   Actual occupation discount is progressive
-- statement:
--   Use the equivalent right-continuous reserve version and the right-continuity of the filtration.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_60.hex_ca.Thm_Renaud2019_Parisian_Bridges_m4PolicyPrePostOccupation
import Theorems.hex_9c.hex_68.Thm_Renaud2019_Parisian_Bridges_progressiveOccupationDiscount
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The actual occupation discount is progressive in the original usual
filtration despite the left-continuous convention for dividends. It can
be evaluated at the delayed grid nodes without changing the model. -/

theorem Renaud2019.Parisian.Bridges.m4ActualPolicyProgressiveDiscount {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hL : UsualRiskModel L) (x p q : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) :
    IsStronglyProgressive 𝓕 (fun t ω => ENNReal.ofReal
      (Real.exp (-q*(t:ℝ)-p*(negativeOccupation (riskProcess L x D) t ω).toReal))) := by sorry
