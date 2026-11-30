-- Prove2me | Theorems.hex_28.hex_aa.Thm_NRR_Geometry_ConvexBody_widthFunction_nonneg
-- name    : NRR.Geometry.ConvexBody.widthFunction_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:28.593531+00:00
-- url     : https://prove2.me/theorems/28aaf8cc-e928-4a80-b5b8-1e78a8b655eb
-- title:
--   Convex Body: width Function nonneg
-- statement:
--   **Nonnegativity.** The width function is always nonnegative.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Width.lean#L62-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Width.lean#L62-L69

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.widthFunction_nonneg (K : ConvexBody E) (u : E) :
    0 ≤ widthFunction K u := by sorry
