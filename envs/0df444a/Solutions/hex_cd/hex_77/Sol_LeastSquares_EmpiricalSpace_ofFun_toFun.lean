-- Prove2me | solution 1 for LeastSquares.EmpiricalSpace.ofFun_toFun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:28:53.323767+00:00
-- url     : https://prove2.me/submissions/786b788c-b6b2-4ea3-893e-d89e8f9d30a0

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
open LeastSquares.EmpiricalSpace
namespace LeastSquares.EmpiricalSpace
theorem _root_.solution (n : ℕ) (v : EmpiricalSpace n) : ofFun n (toFun n v) = v := rfl
end LeastSquares.EmpiricalSpace
