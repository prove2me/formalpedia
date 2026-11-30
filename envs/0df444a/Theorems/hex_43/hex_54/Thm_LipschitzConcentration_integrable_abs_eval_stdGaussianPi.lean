-- Prove2me | Theorems.hex_43.hex_54.Thm_LipschitzConcentration_integrable_abs_eval_stdGaussianPi
-- name    : LipschitzConcentration.integrable_abs_eval_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:15.686243+00:00
-- url     : https://prove2.me/theorems/435435e6-ef11-5d0b-8294-2bd682f9b3e1
-- title:
--   Lipschitz Concentration: integrable abs eval std Gaussian Pi
-- statement:
--   Absolute value of coordinate is integrable
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean#L40-L42
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean#L40-L42

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
open LipschitzConcentration
variable {n : ℕ}

theorem LipschitzConcentration.integrable_abs_eval_stdGaussianPi (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => |w i|) (GaussianMeasure.stdGaussianPi n) := by sorry
