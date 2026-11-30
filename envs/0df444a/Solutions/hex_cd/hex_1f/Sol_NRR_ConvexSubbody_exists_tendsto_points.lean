-- Prove2me | solution 1 for NRR.ConvexSubbody.exists_tendsto_points
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:18:20.462139+00:00
-- url     : https://prove2.me/submissions/cf6d25ab-9f2b-48c1-8b05-8c833e4bc784

import Mathlib
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Theorems.hex_fa.hex_23.Thm_NRR_BodySpace_exists_tendsto_points_of_tendsto_nonemptyCompacts
import Theorems.hex_5e.hex_93.Thm_NRR_ConvexSubbody_tendsto_body


set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution
    {C : ℕ → ConvexSubbody K} {C₀ : ConvexSubbody K}
    (hC : Tendsto C atTop (𝓝 C₀))
    {x : Plane} (hx : x ∈ (C₀.body : Set Plane)) :
    ∃ xseq : ℕ → Plane,
      (∀ m, xseq m ∈ ((C m).body : Set Plane)) ∧
      Tendsto xseq atTop (𝓝 x) :=
  BodySpace.exists_tendsto_points_of_tendsto_nonemptyCompacts (ConvexSubbody.tendsto_body hC) hx
end NRR.ConvexSubbody
