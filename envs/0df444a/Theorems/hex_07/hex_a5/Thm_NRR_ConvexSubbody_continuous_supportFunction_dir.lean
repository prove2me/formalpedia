-- Prove2me | Theorems.hex_07.hex_a5.Thm_NRR_ConvexSubbody_continuous_supportFunction_dir
-- name    : NRR.ConvexSubbody.continuous_supportFunction_dir
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:46:38.734628+00:00
-- url     : https://prove2.me/theorems/07a5a744-a181-4195-b5f5-e32ace6fb241
-- title:
--   Convex Subbody: continuous support Function dir
-- statement:
--   **Fixed-body direction continuity.** For a fixed subbody, `u ↦ h_C(u)` is continuous. The
--   carrier is compact, hence norm-bounded, and the support function is Lipschitz in `u` with that
--   bound.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L171-L193
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/SupportWidthContinuity.lean#L171-L193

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

theorem NRR.ConvexSubbody.continuous_supportFunction_dir (C : ConvexSubbody K) :
    Continuous fun u : Plane => C.supportFunction u := by sorry
