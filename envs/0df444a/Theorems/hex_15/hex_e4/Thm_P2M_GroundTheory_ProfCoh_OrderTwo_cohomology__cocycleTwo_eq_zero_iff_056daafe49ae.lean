-- Prove2me | Theorems.hex_15.hex_e4.Thm_P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__cocycleTwo_eq_zero_iff_056daafe49ae
-- name    : P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__cocycleTwo_eq_zero_iff_056daafe49ae
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:55:57.974153+00:00
-- url     : https://prove2.me/theorems/15e4ff77-52bb-5f42-80e1-59d505cf7552
-- title:
--   P2 M Ground Theory Prof Coh Order Two cohomology  cocycle Two eq zero iff 056daafe49ae: P2 M Ground Theory Prof Coh Order Two cohomology  cocycle Two eq zero iff 056daafe49ae
-- statement:
--   The P2 M Ground Theory Prof Coh Order Two cohomology  cocycle Two eq zero iff 056daafe49ae construction uses the P2 M Ground Theory Prof Coh Order Two cohomology  cocycle Two eq zero iff 056daafe49ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L300-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L300-L317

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
  [DiscreteTopology G] (A : Rep.{0} k G) [IsDiscreteRep A] {c : G}
  (hG : ∀ g : G, g = 1 ∨ g = c) (hc : c ≠ 1)
include hG

theorem P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__cocycleTwo_eq_zero_iff_056daafe49ae (a : A) (ha : A.ρ c a = a) :
    cohomologyπ A 2 (cocycleTwo A hG hc a ha) = 0 ↔ ∃ m : A, a = m + A.ρ c m := by sorry

alias «GroundTheory».«ProfCoh».«OrderTwo».«cohomologyπ_cocycleTwo_eq_zero_iff» := P2M_GroundTheory_ProfCoh_OrderTwo_cohomology__cocycleTwo_eq_zero_iff_056daafe49ae
