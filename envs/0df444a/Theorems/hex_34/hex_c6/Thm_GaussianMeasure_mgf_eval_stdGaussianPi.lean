-- Prove2me | Theorems.hex_34.hex_c6.Thm_GaussianMeasure_mgf_eval_stdGaussianPi
-- name    : GaussianMeasure.mgf_eval_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:32.792709+00:00
-- url     : https://prove2.me/theorems/34c6bbf2-1b08-5baa-b13b-a89f1cde8b2c
-- title:
--   Gaussian Measure: mgf eval std Gaussian Pi
-- statement:
--   MGF of coordinate projection equals standard Gaussian MGF
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L92-L96
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L92-L96

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.mgf_eval_stdGaussianPi (i : Fin n) (t : ℝ) :
    mgf (fun w : Fin n → ℝ => w i) (stdGaussianPi n) t = exp (t^2 / 2) := by sorry
