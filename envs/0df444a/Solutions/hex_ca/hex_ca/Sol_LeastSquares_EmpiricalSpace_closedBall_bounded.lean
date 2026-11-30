-- Prove2me | solution 1 for LeastSquares.EmpiricalSpace_closedBall_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:19:36.216806+00:00
-- url     : https://prove2.me/submissions/4a7e6a4d-d3e2-4e24-841c-0bf00c72a39d

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (r : ℝ) :
    Bornology.IsBounded (Metric.closedBall (0 : EmpiricalSpace n) r) :=
  Metric.isBounded_closedBall
end LeastSquares
