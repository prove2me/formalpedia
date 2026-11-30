-- Prove2me | Theorems.hex_1e.hex_b5.Thm_NRR_Geometry_ConvexBody_mem_imageLinearIsometryEquiv
-- name    : NRR.Geometry.ConvexBody.mem_imageLinearIsometryEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:44:28.757245+00:00
-- url     : https://prove2.me/theorems/1eb59493-49a9-520c-8359-7d334faef569
-- title:
--   Convex Body: mem image Linear Isometry Equiv
-- statement:
--   The Convex Body construction uses the mem image Linear Isometry Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L139-L142
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L139-L142

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.mem_imageLinearIsometryEquiv (K : ConvexBody E) (e : E ≃ₗᵢ[ℝ] F) (y : F) :
    y ∈ (K.imageLinearIsometryEquiv e : Set F) ↔ e.symm y ∈ (K : Set E) := by sorry
