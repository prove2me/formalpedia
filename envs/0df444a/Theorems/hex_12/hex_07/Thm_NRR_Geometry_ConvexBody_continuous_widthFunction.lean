-- Prove2me | Theorems.hex_12.hex_07.Thm_NRR_Geometry_ConvexBody_continuous_widthFunction
-- name    : NRR.Geometry.ConvexBody.continuous_widthFunction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:47.173959+00:00
-- url     : https://prove2.me/theorems/1207533b-ca09-43ab-95a6-6a60c439cf8c
-- title:
--   Convex Body: continuous width Function
-- statement:
--   **Full-space continuity** of the width function in the direction variable.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthContinuity.lean#L40-L45
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthContinuity.lean#L40-L45

import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.continuous_widthFunction
    (K : ConvexBody E) :
    Continuous (fun u : E => widthFunction K u) := by sorry
