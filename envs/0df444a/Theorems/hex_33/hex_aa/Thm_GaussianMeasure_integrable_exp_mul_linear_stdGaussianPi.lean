-- Prove2me | Theorems.hex_33.hex_aa.Thm_GaussianMeasure_integrable_exp_mul_linear_stdGaussianPi
-- name    : GaussianMeasure.integrable_exp_mul_linear_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:00.156694+00:00
-- url     : https://prove2.me/theorems/33aafa21-2132-5c1d-8f7f-a43440ab0f3a
-- title:
--   Gaussian Measure: integrable exp mul linear std Gaussian Pi
-- statement:
--   Linear combinations of Gaussians have integrable exponentials
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L213-L223
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L213-L223

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.integrable_exp_mul_linear_stdGaussianPi (a : Fin n → ℝ) (t : ℝ) :
    Integrable (fun w => exp (t * ∑ i, a i * w i)) (stdGaussianPi n) := by sorry
