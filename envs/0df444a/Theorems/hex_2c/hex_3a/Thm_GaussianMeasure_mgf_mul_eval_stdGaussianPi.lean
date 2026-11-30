-- Prove2me | Theorems.hex_2c.hex_3a.Thm_GaussianMeasure_mgf_mul_eval_stdGaussianPi
-- name    : GaussianMeasure.mgf_mul_eval_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:52.12474+00:00
-- url     : https://prove2.me/theorems/2c3a4b90-5505-515d-8c19-869e4b7485ec
-- title:
--   Gaussian Measure: mgf mul eval std Gaussian Pi
-- statement:
--   MGF of scaled coordinate a * w_i
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L130-L140
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L130-L140

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.mgf_mul_eval_stdGaussianPi (a : ℝ) (i : Fin n) (t : ℝ) :
    mgf (fun w : Fin n → ℝ => a * w i) (stdGaussianPi n) t = exp ((t * a)^2 / 2) := by sorry
