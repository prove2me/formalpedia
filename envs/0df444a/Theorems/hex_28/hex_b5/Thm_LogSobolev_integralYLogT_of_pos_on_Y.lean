-- Prove2me | Theorems.hex_28.hex_b5.Thm_LogSobolev_integralYLogT_of_pos_on_Y
-- name    : LogSobolev.integralYLogT_of_pos_on_Y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:01:48.929024+00:00
-- url     : https://prove2.me/theorems/28b5ec74-f586-5437-91c5-b00e6ef04efa
-- title:
--   Log Sobolev: integral YLog T of pos on Y
-- statement:
--   When T > 0 a.e. on {Y > 0}, the EReal integral equals the real integral.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L102-L106
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualEntApp.lean#L102-L106

import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Definitions.hex_45.hex_51.Def_SLT_GaussianLSI_DualEntApp
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Classical
open scoped ENNReal NNReal EReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.integralYLogT_of_pos_on_Y (Y T : Ω → ℝ)
    (hT_pos_on_Y : ∀ᵐ ω ∂μ, 0 < Y ω → 0 < T ω) :
    integralYLogT μ Y T =
      ((∫ ω, Y ω * (Real.log (T ω) - Real.log (∫ ω', T ω' ∂μ)) ∂μ) : ℝ) := by sorry
