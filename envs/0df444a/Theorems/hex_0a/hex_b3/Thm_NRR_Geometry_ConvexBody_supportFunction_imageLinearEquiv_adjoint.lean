-- Prove2me | Theorems.hex_0a.hex_b3.Thm_NRR_Geometry_ConvexBody_supportFunction_imageLinearEquiv_adjoint
-- name    : NRR.Geometry.ConvexBody.supportFunction_imageLinearEquiv_adjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:10:06.159486+00:00
-- url     : https://prove2.me/theorems/0ab3c8f1-f31b-55f6-b40b-3d630b3a1e83
-- title:
--   Convex Body: support Function image Linear Equiv adjoint
-- statement:
--   **Image under a continuous linear equivalence (adjoint form).** `h_{eK}(u) = h_K(eᵀ u)`,
--   where `eᵀ = ContinuousLinearMap.adjoint (e : E →L[ℝ] F)`.
--
--   This is the transformation-API spelling of the base-module lemma
--   `supportFunction_imageLinearEquiv`. The naive `e.symm` form is false unless `e` is an isometry
--   (compare `supportFunction_imageLinearIsometryEquiv`). Completeness of `E` and `F` is required
--   for the adjoint to exist (automatic in finite dimensions).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L183-L188
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L183-L188

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.supportFunction_imageLinearEquiv_adjoint
    [CompleteSpace E] [CompleteSpace F]
    (K : ConvexBody E) (e : E ≃L[ℝ] F) (u : F) :
    supportFunction (K.imageLinearEquiv e) u =
      supportFunction K (ContinuousLinearMap.adjoint (e : E →L[ℝ] F) u) := by sorry
