-- Prove2me | solution 2 for LeastSquares.innerProductProcess_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:39:24.713128+00:00
-- url     : https://prove2.me/submissions/d23409ee-5b01-4ca8-8e07-5e1e4bf760f7

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
theorem solution (n : ℕ) (v : EmpiricalSpace n) :
    Measurable (fun w => innerProductProcess n v w) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold innerProductProcess; first | fun_prop | continuity | measurability | simp_all | aesop)
