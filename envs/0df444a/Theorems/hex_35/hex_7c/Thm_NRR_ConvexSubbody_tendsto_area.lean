-- Prove2me | Theorems.hex_35.hex_7c.Thm_NRR_ConvexSubbody_tendsto_area
-- name    : NRR.ConvexSubbody.tendsto_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:24:30.036737+00:00
-- url     : https://prove2.me/theorems/357ca626-1e0a-5ecc-88f2-eb7ecfe05619
-- title:
--   Convex Subbody: tendsto area
-- statement:
--   **Filter-level area convergence.** Along any Hausdorff-convergent family of subbodies, the
--   areas converge.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L102-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/AreaContinuity.lean#L102-L107

import Mathlib
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
set_option autoImplicit true
open MeasureTheory
open Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.tendsto_area
    {α : Type*} {l : Filter α}
    {C : α → ConvexSubbody K} {C₀ : ConvexSubbody K}
    (hC : Tendsto C l (𝓝 C₀)) :
    Tendsto (fun a => (C a).area) l (𝓝 C₀.area) := by sorry
