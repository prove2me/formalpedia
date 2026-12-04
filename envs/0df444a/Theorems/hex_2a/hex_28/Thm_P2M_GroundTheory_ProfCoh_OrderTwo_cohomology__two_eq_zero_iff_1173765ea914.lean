-- Prove2me | Theorems.hex_2a.hex_28.Thm_P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__two_eq_zero_iff_1173765ea914
-- name    : P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__two_eq_zero_iff_1173765ea914
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:56:15.683946+00:00
-- url     : https://prove2.me/theorems/2a283837-cccf-513d-a3f7-44d856c5370c
-- title:
--   P2 M Ground Theory Prof Coh Order Two cohomology  two eq zero iff 1173765ea914: P2 M Ground Theory Prof Coh Order Two cohomology  two eq zero iff 1173765ea914
-- statement:
--   The P2 M Ground Theory Prof Coh Order Two cohomology  two eq zero iff 1173765ea914 construction uses the P2 M Ground Theory Prof Coh Order Two cohomology  two eq zero iff 1173765ea914 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L140-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L140-L158

import Mathlib
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_5f.hex_6d.Def_GroundTheory_ProfiniteCohomology_RealPlaces_OrderTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory groupCohomology
open GroundTheory.ProfCoh.OrderTwo
variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} k G) [IsDiscreteRep A]
variable [DiscreteTopology G]

theorem P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__two_eq_zero_iff_1173765ea914 (z : _root_.GroundTheory.ProfCoh.cocycles A 2) :
    cohomologyπ A 2 z = 0 ↔ ∃ f : G → A, ∀ g h : G,
      cochainOf A (cocycleι A 2 z) ![g, h] = A.ρ g (f h) - f (g * h) + f g := by sorry

alias «GroundTheory».«ProfCoh».«OrderTwo».«cohomologyπ_two_eq_zero_iff» := P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__two_eq_zero_iff_1173765ea914
