-- Prove2me | Theorems.hex_3a.hex_97.Thm_NRR_ConvexSubbody_supportFunction_eq_sSup
-- name    : NRR.ConvexSubbody.supportFunction_eq_sSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:45:50.730142+00:00
-- url     : https://prove2.me/theorems/3a97e6a9-c00e-54b6-9c6d-9d530d32ecd9
-- title:
--   Convex Subbody: support Function eq s Sup
-- statement:
--   Unfolding lemma for the subbody support function.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L123-L125
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L123-L125

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_b9.hex_10.Thm_NRR_Geometry_ConvexBody_supportFunction_eq_sSup

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.supportFunction_eq_sSup (C : ConvexSubbody K) (u : Plane) :
    C.supportFunction u = sSup ((fun x : Plane => (inner ℝ x u : ℝ)) '' (C.body : Set Plane)) := by sorry
