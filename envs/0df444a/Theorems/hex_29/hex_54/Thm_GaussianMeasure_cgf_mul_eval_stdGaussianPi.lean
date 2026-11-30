-- Prove2me | Theorems.hex_29.hex_54.Thm_GaussianMeasure_cgf_mul_eval_stdGaussianPi
-- name    : GaussianMeasure.cgf_mul_eval_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:52.415627+00:00
-- url     : https://prove2.me/theorems/2954dd57-ad92-58f3-8993-9c0b6f26789e
-- title:
--   Gaussian Measure: cgf mul eval std Gaussian Pi
-- statement:
--   CGF of scaled coordinate a * w_i
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L143-L147
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L143-L147

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.cgf_mul_eval_stdGaussianPi (a : ℝ) (i : Fin n) (t : ℝ) :
    cgf (fun w : Fin n → ℝ => a * w i) (stdGaussianPi n) t = (t * a)^2 / 2 := by sorry
