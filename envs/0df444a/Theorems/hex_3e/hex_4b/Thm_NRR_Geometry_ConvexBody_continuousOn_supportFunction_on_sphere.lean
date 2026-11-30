-- Prove2me | Theorems.hex_3e.hex_4b.Thm_NRR_Geometry_ConvexBody_continuousOn_supportFunction_on_sphere
-- name    : NRR.Geometry.ConvexBody.continuousOn_supportFunction_on_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:12:43.744146+00:00
-- url     : https://prove2.me/theorems/3e4bf165-a70d-5e2e-a694-709655b2d5a9
-- title:
--   Convex Body: continuous On support Function on sphere
-- statement:
--   **Continuity on the unit sphere**, an immediate corollary of full-space continuity.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L116-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean#L116-L119

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
set_option autoImplicit true
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.continuousOn_supportFunction_on_sphere
    (K : ConvexBody E) :
    ContinuousOn (fun u : E => supportFunction K u) (Metric.sphere (0 : E) 1) := by sorry
