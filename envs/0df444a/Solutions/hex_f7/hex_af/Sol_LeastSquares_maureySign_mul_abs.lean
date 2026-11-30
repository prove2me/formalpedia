-- Prove2me | solution 1 for LeastSquares.maureySign_mul_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:23:01.483768+00:00
-- url     : https://prove2.me/submissions/8d4dbbdf-f9e8-47eb-a738-4facfe8106d7

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
import Theorems.hex_93.hex_dc.Thm_LeastSquares_abs_mul_maureySign

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : ℝ) : maureySign x * |x| = x := by
  rw [mul_comm, abs_mul_maureySign]
end LeastSquares
