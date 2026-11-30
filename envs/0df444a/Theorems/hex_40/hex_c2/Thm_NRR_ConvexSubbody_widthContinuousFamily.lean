-- Prove2me | Theorems.hex_40.hex_c2.Thm_NRR_ConvexSubbody_widthContinuousFamily
-- name    : NRR.ConvexSubbody.widthContinuousFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:46:09.649637+00:00
-- url     : https://prove2.me/theorems/40c20c97-a808-5801-bfca-b4270551b303
-- title:
--   Convex Subbody: width Continuous Family
-- statement:
--   **Width continuous family** for `ConvexSubbody K`: the joint map `(C, u) ↦ w_C(u)` is
--   continuous.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L294-L296
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L294-L296

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.widthContinuousFamily :
    Continuous fun z : ConvexSubbody K × Plane => z.1.widthFunction z.2 := by sorry
