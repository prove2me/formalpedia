-- Prove2me | Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
-- name    : Matrix.singularValues_toEuclideanLin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:03:05.385686+00:00
-- url     : https://prove2.me/theorems/4466f3d0-5b90-5468-867a-863886076536
-- title:
--   Matrix: singular Values to Euclidean Lin
-- statement:
--   The Matrix construction uses the singular Values to Euclidean Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L82-L84
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L82-L84

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.singularValues_toEuclideanLin (A : Matrix m n 𝕜) :
    A.singularValues = A.toEuclideanLin.singularValues := by sorry

attribute [defeq] Matrix.singularValues_toEuclideanLin
