-- Prove2me | solution 1 for LeastSquares.EmpiricalSpace.dist_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:56:04.577496+00:00
-- url     : https://prove2.me/submissions/ab3d6203-e344-4747-9413-6d0f85047741

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Theorems.hex_b2.hex_be.Thm_LeastSquares_empiricalNorm_nonneg

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
open LeastSquares.EmpiricalSpace
namespace LeastSquares.EmpiricalSpace
theorem _root_.solution (n : ℕ) (a b : EmpiricalSpace n) : 0 ≤ dist a b :=
  empiricalNorm_nonneg n (a - b)
end LeastSquares.EmpiricalSpace
