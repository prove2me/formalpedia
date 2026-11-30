-- Prove2me | Theorems.hex_25.hex_fc.Thm_NRR_Geometry_ConvexBody_continuousAt_supportFunction
-- name    : NRR.Geometry.ConvexBody.continuousAt_supportFunction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:06:02.909815+00:00
-- url     : https://prove2.me/theorems/25fcb8d3-7780-5aa9-9cf6-1331188e9ac6
-- title:
--   Convex Body: continuous At support Function
-- statement:
--   **Continuity at a point.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L95-L98
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L95-L98

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
set_option autoImplicit true
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.continuousAt_supportFunction
    (K : ConvexBody E) (u : E) :
    ContinuousAt (fun v : E => supportFunction K v) u := by sorry
