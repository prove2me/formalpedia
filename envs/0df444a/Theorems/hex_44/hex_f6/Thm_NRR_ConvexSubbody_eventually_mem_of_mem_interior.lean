-- Prove2me | Theorems.hex_44.hex_f6.Thm_NRR_ConvexSubbody_eventually_mem_of_mem_interior
-- name    : NRR.ConvexSubbody.eventually_mem_of_mem_interior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:31:25.839223+00:00
-- url     : https://prove2.me/theorems/44f6a01a-0420-5762-8ee0-b64b5a0990db
-- title:
--   Convex Subbody: eventually mem of mem interior
-- statement:
--   The Convex Subbody construction uses the eventually mem of mem interior property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean#L174-L186
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean#L174-L186

import Mathlib
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.eventually_mem_of_mem_interior
    {α : Type*} {l : Filter α}
    {C : α → ConvexSubbody K} {C₀ : ConvexSubbody K}
    (hC : Tendsto C l (𝓝 C₀))
    {x : Plane} (hx : x ∈ interior (C₀.body : Set Plane)) :
    ∀ᶠ a in l, x ∈ ((C a).body : Set Plane) := by sorry
