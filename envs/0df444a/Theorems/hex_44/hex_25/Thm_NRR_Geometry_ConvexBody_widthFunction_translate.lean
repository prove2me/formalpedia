-- Prove2me | Theorems.hex_44.hex_25.Thm_NRR_Geometry_ConvexBody_widthFunction_translate
-- name    : NRR.Geometry.ConvexBody.widthFunction_translate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:50:16.119522+00:00
-- url     : https://prove2.me/theorems/4425fd5f-b37b-5b41-9cfb-8c8b0a013282
-- title:
--   Convex Body: width Function translate
-- statement:
--   **Translation invariance.** The width is unchanged under translating the body.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthIdentities.lean#L41-L45
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthIdentities.lean#L41-L45

import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.widthFunction_translate
    (K : ConvexBody E) (a u : E) :
    widthFunction (K.translate a) u = widthFunction K u := by sorry
