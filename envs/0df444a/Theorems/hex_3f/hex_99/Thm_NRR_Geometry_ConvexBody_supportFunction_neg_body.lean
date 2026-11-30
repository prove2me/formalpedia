-- Prove2me | Theorems.hex_3f.hex_99.Thm_NRR_Geometry_ConvexBody_supportFunction_neg_body
-- name    : NRR.Geometry.ConvexBody.supportFunction_neg_body
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:44:10.320893+00:00
-- url     : https://prove2.me/theorems/3f992d2b-1692-5414-97a0-54a5326969b2
-- title:
--   Convex Body: support Function neg body
-- statement:
--   **Reflection.** `h_{-K}(u) = h_K(-u)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L110-L126
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionTransform.lean#L110-L126

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.supportFunction_neg_body
    (K : ConvexBody E) (u : E) :
    supportFunction K.neg u = supportFunction K (-u) := by sorry
