-- Prove2me | Theorems.hex_1d.hex_fd.Thm_Matrix_vecMulVec_star_toEuclideanLin_eq_rankOne
-- name    : Matrix.vecMulVec_star_toEuclideanLin_eq_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:03:09.194614+00:00
-- url     : https://prove2.me/theorems/1dfd1526-2a66-5787-94da-1ed2d36a4300
-- title:
--   Matrix: vec Mul Vec star to Euclidean Lin eq rank One
-- statement:
--   The Euclidean linear map of `vecMulVec u (star v)` is the rank-one operator `u ⊗ v*`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L362-L369
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L362-L369

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.vecMulVec_star_toEuclideanLin_eq_rankOne
    (u : EuclideanSpace 𝕜 m) (v : EuclideanSpace 𝕜 n) :
    (Matrix.vecMulVec u (star v)).toEuclideanLin =
      (InnerProductSpace.rankOne 𝕜 u v).toLinearMap := by sorry
