-- Prove2me | Theorems.hex_0a.hex_fd.Thm_Submodule_orthogonalProjectionOnto_eq_sum_rankOne
-- name    : Submodule.orthogonalProjectionOnto_eq_sum_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:43:45.93439+00:00
-- url     : https://prove2.me/theorems/0afd17a6-4f9c-5541-821e-7db150964a19
-- title:
--   Submodule: orthogonal Projection Onto eq sum rank One
-- statement:
--   Orthogonal projection onto `U`, valued in `U`, as a sum of rank-one maps associated to an
--   orthonormal basis of `U`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L717-L720
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L717-L720

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]

theorem Submodule.orthogonalProjectionOnto_eq_sum_rankOne (b : OrthonormalBasis ι 𝕜 U) :
    U.orthogonalProjectionOnto =
      ∑ i : ι, InnerProductSpace.rankOne 𝕜 (b i) (b i : E) := by sorry
