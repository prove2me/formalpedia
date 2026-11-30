-- Prove2me | Theorems.hex_32.hex_57.Thm_NRR_ConvexSubbody_eventually_mem_iff_of_not_mem_frontier
-- name    : NRR.ConvexSubbody.eventually_mem_iff_of_not_mem_frontier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:20:04.407731+00:00
-- url     : https://prove2.me/theorems/32578170-ad9c-560a-abd7-9324d04fed93
-- title:
--   Convex Subbody: eventually mem iff of not mem frontier
-- statement:
--   The Convex Subbody construction uses the eventually mem iff of not mem frontier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean#L192-L204
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean#L192-L204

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

theorem NRR.ConvexSubbody.eventually_mem_iff_of_not_mem_frontier
    {α : Type*} {l : Filter α}
    {C : α → ConvexSubbody K} {C₀ : ConvexSubbody K}
    (hC : Tendsto C l (𝓝 C₀))
    {x : Plane} (hx : x ∉ frontier (C₀.body : Set Plane)) :
    ∀ᶠ a in l,
      (x ∈ ((C a).body : Set Plane) ↔ x ∈ (C₀.body : Set Plane)) := by sorry
