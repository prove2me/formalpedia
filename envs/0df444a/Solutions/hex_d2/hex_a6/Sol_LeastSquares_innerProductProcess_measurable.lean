-- Prove2me | solution 1 for LeastSquares.innerProductProcess_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:43.640843+00:00
-- url     : https://prove2.me/submissions/0043815d-ee84-4fec-b85d-9a19f46a2adf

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
namespace LeastSquares
theorem _root_.solution (n : ℕ) (v : EmpiricalSpace n) :
    Measurable (fun w => innerProductProcess n v w) := by
  unfold innerProductProcess
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul
  · exact measurable_pi_apply i
  · exact measurable_const
end LeastSquares
