-- Prove2me | solution 3 for GaussianMeasure.measurable_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:21:09.187486+00:00
-- url     : https://prove2.me/submissions/678013b6-8f80-43a5-aef3-c39059c0472d

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
theorem solution (i : Fin n) : Measurable (fun w : Fin n → ℝ => w i) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
