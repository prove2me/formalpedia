-- Prove2me | solution 1 for LeastSquares.l1norm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:16:55.366328+00:00
-- url     : https://prove2.me/submissions/587eba19-88c7-4f50-8ca0-bc012948c7a6

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1norm θ :=
  Finset.sum_nonneg fun i _ => norm_nonneg (θ i)
end LeastSquares
