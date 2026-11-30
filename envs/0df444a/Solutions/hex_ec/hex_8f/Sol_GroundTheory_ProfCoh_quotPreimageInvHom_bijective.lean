-- Prove2me | solution 1 for GroundTheory.ProfCoh.quotPreimageInvHom_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:17:59.508421+00:00
-- url     : https://prove2.me/submissions/f4024353-719f-4369-93d4-f3887efdbc01

import Mathlib
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Theorems.hex_bd.hex_33.Thm_GroundTheory_ProfCoh_le_quotPreimage
import Theorems.hex_5b.hex_f5.Thm_GroundTheory_ProfCoh_cohomologyRes_comp_cohomologyInflQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GroundTheory.ProfCoh.cohomologyRes_comp_cohomologyInflQuot

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G] {U V : Subgroup G} [(V.subgroupOf U).Normal]
  (C : Rep.{u} k G) [IsDiscreteRep C]
omit [TopologicalSpace G] [IsTopologicalGroup G] [IsDiscreteRep C]
namespace GroundTheory.ProfCoh
theorem _root_.solution (hVU : V ≤ U) (S : Subgroup (U ⧸ V.subgroupOf U)) :
    Function.Bijective (quotPreimageInvHom C hVU S).hom := by
  refine ⟨fun a b h => ?_, fun c => ?_⟩
  · apply Subtype.ext
    have := congrArg Subtype.val h
    exact this
  refine ⟨⟨c.1, fun n => c.2 ⟨⟨n.1.1, le_quotPreimage hVU S n.2⟩, n.2⟩⟩, rfl⟩
end GroundTheory.ProfCoh
