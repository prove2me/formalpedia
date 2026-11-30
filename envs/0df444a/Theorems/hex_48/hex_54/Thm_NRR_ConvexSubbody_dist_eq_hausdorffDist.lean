-- Prove2me | Theorems.hex_48.hex_54.Thm_NRR_ConvexSubbody_dist_eq_hausdorffDist
-- name    : NRR.ConvexSubbody.dist_eq_hausdorffDist
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:11:56.32496+00:00
-- url     : https://prove2.me/theorems/4854ad4c-d486-531a-b584-d712275cb7c1
-- title:
--   Convex Subbody: dist eq hausdorff Dist
-- statement:
--   The inherited distance on `ConvexSubbody K` is the Hausdorff distance of the carriers.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L76-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Topology.lean#L76-L79

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.dist_eq_hausdorffDist (C D : ConvexSubbody K) :
    dist C D = Metric.hausdorffDist (C.body : Set Plane) (D.body : Set Plane) := by sorry
