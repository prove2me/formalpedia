-- Prove2me | Theorems.hex_29.hex_22.Thm_NRR_ConvexSubbody_inner_le_supportFunction
-- name    : NRR.ConvexSubbody.inner_le_supportFunction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:45:32.582449+00:00
-- url     : https://prove2.me/theorems/292200b8-8962-56a3-9a5d-cf5ef9bcb0dd
-- title:
--   Convex Subbody: inner le support Function
-- statement:
--   Every point of the carrier gives an inner product bounded by the support function.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L145-L148
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L145-L148

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_93.hex_a8.Thm_NRR_Geometry_ConvexBody_inner_le_supportFunction

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.inner_le_supportFunction (C : ConvexSubbody K) {x u : Plane}
    (hx : x ∈ (C.body : Set Plane)) :
    (inner ℝ x u : ℝ) ≤ C.supportFunction u := by sorry
