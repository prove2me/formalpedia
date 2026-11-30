-- Prove2me | Theorems.hex_2c.hex_d0.Thm_LeastSquares_empiricalProcess_neg_w
-- name    : LeastSquares.empiricalProcess_neg_w
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:43:12.720945+00:00
-- url     : https://prove2.me/theorems/2cd0bb19-46cc-52f6-a98a-c9d9f48357fb
-- title:
--   Least Squares: empirical Process neg w
-- statement:
--   Negating w negates the empirical process
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L53-L56
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean#L53-L56

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {X : Type*}

theorem LeastSquares.empiricalProcess_neg_w (n : ℕ) (x : Fin n → X) (g : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g (fun i => -(w i)) = -empiricalProcess n x g w := by sorry
