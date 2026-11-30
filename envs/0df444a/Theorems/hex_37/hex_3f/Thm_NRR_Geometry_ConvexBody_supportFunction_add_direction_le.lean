-- Prove2me | Theorems.hex_37.hex_3f.Thm_NRR_Geometry_ConvexBody_supportFunction_add_direction_le
-- name    : NRR.Geometry.ConvexBody.supportFunction_add_direction_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:27.335172+00:00
-- url     : https://prove2.me/theorems/373faed8-a03f-468a-8cc4-7e3dc13eab53
-- title:
--   Convex Body: support Function add direction le
-- statement:
--   **Subadditivity in the direction.** `h_K(u + v) ≤ h_K(u) + h_K(v)`. Note that equality does
--   *not* hold in general.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L88-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L88-L94

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.supportFunction_add_direction_le
    (K : ConvexBody E) (u v : E) :
    supportFunction K (u + v) ≤ supportFunction K u + supportFunction K v := by sorry
