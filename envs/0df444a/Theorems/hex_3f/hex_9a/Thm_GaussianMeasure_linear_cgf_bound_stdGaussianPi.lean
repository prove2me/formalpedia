-- Prove2me | Theorems.hex_3f.hex_9a.Thm_GaussianMeasure_linear_cgf_bound_stdGaussianPi
-- name    : GaussianMeasure.linear_cgf_bound_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:56.949888+00:00
-- url     : https://prove2.me/theorems/3f9ae61b-0bfc-580d-9aff-0f2db22b6d51
-- title:
--   Gaussian Measure: linear cgf bound std Gaussian Pi
-- statement:
--   The CGF bound for linear functions (sub-Gaussian condition)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L204-L208
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L204-L208

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.linear_cgf_bound_stdGaussianPi (a : Fin n → ℝ) (t : ℝ) :
    cgf (fun w => ∑ i, a i * w i) (stdGaussianPi n) t ≤
      t^2 * (Real.sqrt (∑ i, (a i)^2))^2 / 2 := by sorry
