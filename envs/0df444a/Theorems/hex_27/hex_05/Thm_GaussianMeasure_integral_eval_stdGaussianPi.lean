-- Prove2me | Theorems.hex_27.hex_05.Thm_GaussianMeasure_integral_eval_stdGaussianPi
-- name    : GaussianMeasure.integral_eval_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:08.283567+00:00
-- url     : https://prove2.me/theorems/2705be31-9a23-5d61-bbcf-54bbe6130104
-- title:
--   Gaussian Measure: integral eval std Gaussian Pi
-- statement:
--   Integral of coordinate projection equals 0 (since Gaussian has mean 0)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L391-L402
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L391-L402

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.integral_eval_stdGaussianPi (i : Fin n) :
    ∫ w, w i ∂(stdGaussianPi n) = 0 := by sorry
