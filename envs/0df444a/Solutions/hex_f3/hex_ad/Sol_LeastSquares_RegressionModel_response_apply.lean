-- Prove2me | solution 1 for LeastSquares.RegressionModel.response_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:51.17003+00:00
-- url     : https://prove2.me/submissions/9d3d34a8-a886-4e17-a0f7-77aef10a5054

import Mathlib
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}
variable {n : ℕ}
namespace LeastSquares
namespace RegressionModel
theorem _root_.solution (M : RegressionModel n X) (w : Fin n → ℝ) (i : Fin n) :
    M.response w i = M.f_star (M.x i) + M.σ * w i := rfl
end RegressionModel
end LeastSquares
