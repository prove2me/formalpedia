-- Prove2me | solution 1 for LeastSquares.l1EmpiricalImage_dist_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:50:37.918534+00:00
-- url     : https://prove2.me/submissions/a512c0cb-b55a-402e-8f93-e44374479b86

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (h : (EuclideanSpace ℝ (Fin d)) → ℝ) :
    dist (l1EmpiricalImage x h) (0 : EmpiricalSpace n) = empiricalNorm n (fun i => h (x i)) := by
  unfold dist EmpiricalSpace.instDist
  show empiricalNorm n ((l1EmpiricalImage x h) - (0 : EmpiricalSpace n)) = empiricalNorm n (fun i => h (x i))
  congr 1
  ext i
  -- (l1EmpiricalImage x h - 0) i = h (x i)
  show (l1EmpiricalImage x h) i - (0 : EmpiricalSpace n) i = h (x i)
  have h0 : (0 : EmpiricalSpace n) i = 0 := rfl
  rw [l1EmpiricalImage, h0, sub_zero]
end LeastSquares
