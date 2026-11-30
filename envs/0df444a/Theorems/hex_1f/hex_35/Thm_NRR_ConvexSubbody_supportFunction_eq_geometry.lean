-- Prove2me | Theorems.hex_1f.hex_35.Thm_NRR_ConvexSubbody_supportFunction_eq_geometry
-- name    : NRR.ConvexSubbody.supportFunction_eq_geometry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:46:41.055121+00:00
-- url     : https://prove2.me/theorems/1f3524dc-a4d3-5ac5-b589-ba9869c64d9e
-- title:
--   Convex Subbody: support Function eq geometry
-- statement:
--   **Agreement with the geometry support function.** Whenever a subbody shares its carrier with a
--   solid geometry body, the two support functions coincide (both are the `sSup` of `⟪·, u⟫` over the
--   common carrier). This certifies that `ConvexSubbody.supportFunction` is the standard support
--   function, extended to possibly-degenerate carriers.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L154-L157
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L154-L157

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

theorem NRR.ConvexSubbody.supportFunction_eq_geometry (C : ConvexSubbody K) (G : Geometry.ConvexBody Plane)
    (h : (C.body : Set Plane) = (G : Set Plane)) (u : Plane) :
    C.supportFunction u = G.supportFunction u := by sorry
