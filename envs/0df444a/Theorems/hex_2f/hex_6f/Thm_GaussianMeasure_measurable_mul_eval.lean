-- Prove2me | Theorems.hex_2f.hex_6f.Thm_GaussianMeasure_measurable_mul_eval
-- name    : GaussianMeasure.measurable_mul_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:39.102296+00:00
-- url     : https://prove2.me/theorems/2f6f5518-29da-5604-98ab-811902810abb
-- title:
--   Gaussian Measure: measurable mul eval
-- statement:
--   Measurability of scaled coordinates
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L125-L127
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean#L125-L127

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}

theorem GaussianMeasure.measurable_mul_eval (a : Fin n → ℝ) (i : Fin n) :
    Measurable (fun w : Fin n → ℝ => a i * w i) := by sorry
