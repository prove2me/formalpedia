-- Prove2me | solution 1 for GroundTheory.ProfCoh.PreClassFormation.resLE_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:59:40.978047+00:00
-- url     : https://prove2.me/submissions/ce270d57-c51d-4932-9540-2611bab20749

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom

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
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
open GroundTheory.ProfCoh.PreClassFormation
variable {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
namespace GroundTheory.ProfCoh.PreClassFormation
theorem _root_.solution {U V : OpenSubgroup G} (h : V ≤ U) (hV : Function.Injective (F.inv V))
    (x : H2Open C U) :
    (cohomologyResLE C (show (V : Subgroup G) ≤ U from h) 2).hom x = 0 ↔
      (V : Subgroup G).relIndex U • F.inv U x = 0 := by
  rw [← F.inv_res U V h x]
  exact ⟨fun hx => by rw [hx, map_zero], fun hx => hV (by rw [hx, map_zero])⟩
end GroundTheory.ProfCoh.PreClassFormation
