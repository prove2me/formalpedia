-- Prove2me | Theorems.hex_20.hex_42.Thm_Submodule_starProjection_apply_eq_sum
-- name    : Submodule.starProjection_apply_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:43:46.528727+00:00
-- url     : https://prove2.me/theorems/20426315-7a68-56d9-ab05-db0fe0b4f17d
-- title:
--   Submodule: star Projection apply eq sum
-- statement:
--   Orthogonal projection onto `U`, as an endomorphism, expanded in an orthonormal basis of `U`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L723-L727
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L723-L727

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]

theorem Submodule.starProjection_apply_eq_sum (b : OrthonormalBasis ι 𝕜 U) (x : E) :
    U.starProjection x =
      ∑ i : ι, inner 𝕜 (b i : E) x • (b i : E) := by sorry
