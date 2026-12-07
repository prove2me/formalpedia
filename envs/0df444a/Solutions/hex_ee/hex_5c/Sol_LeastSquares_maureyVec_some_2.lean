-- Prove2me | solution 2 for LeastSquares.maureyVec_some
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:33:41.748572+00:00
-- url     : https://prove2.me/submissions/79154297-fa1f-4805-936b-ae856084acac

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
theorem solution (x : Fin n → EuclideanSpace ℝ (Fin d)) (R : ℝ) (j : Fin d) (b : Bool) :
    maureyVec x R (some (j, b)) = scaledSignedColumn x R j b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
