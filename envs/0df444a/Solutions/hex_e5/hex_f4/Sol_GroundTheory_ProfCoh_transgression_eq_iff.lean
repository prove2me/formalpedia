-- Prove2me | solution 1 for GroundTheory.ProfCoh.transgression_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:53:22.394287+00:00
-- url     : https://prove2.me/submissions/54670683-8879-4d13-8dd7-6d616d06ac9d

import Mathlib
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
import Theorems.hex_1b.hex_be.Thm_GroundTheory_ProfCoh_isTransgression_transgression

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
variable [CompactSpace G] [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (hN : IsClosed (N : Set G)) (h : cohomologyConjInvariants A N 1)
    (t : cohomology (A.quotientToInvariants N) 2) :
    transgression A N hN h = t ↔ IsTransgression A N h t :=
  ⟨fun e => e ▸ isTransgression_transgression A N hN h,
    fun ht => (isTransgression_transgression A N hN h).unique ht⟩
end GroundTheory.ProfCoh
