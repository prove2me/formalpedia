-- Prove2me | Theorems.hex_08.hex_da.Thm_GaussianMeasure_cgf_eval_stdGaussianPi
-- name    : GaussianMeasure.cgf_eval_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:30:28.001823+00:00
-- url     : https://prove2.me/theorems/08dafdc8-5a26-5efb-b43c-32938dd6f7b5
-- title:
--   Gaussian Measure: cgf eval std Gaussian Pi
-- statement:
--   CGF of coordinate projection equals t²/2
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L99-L103
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L99-L103

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.cgf_eval_stdGaussianPi (i : Fin n) (t : ℝ) :
    cgf (fun w : Fin n → ℝ => w i) (stdGaussianPi n) t = t^2 / 2 := by sorry
