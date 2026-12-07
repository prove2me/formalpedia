-- Prove2me | solution 2 for GaussianMeasure.measurable_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:10.815485+00:00
-- url     : https://prove2.me/submissions/fb434dc6-3a32-4204-8296-361a5b97f1a7

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
theorem solution (i : Fin n) : Measurable (fun w : Fin n → ℝ => w i) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
