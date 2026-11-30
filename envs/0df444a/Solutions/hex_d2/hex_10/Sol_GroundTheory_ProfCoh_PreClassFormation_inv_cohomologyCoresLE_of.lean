-- Prove2me | solution 1 for GroundTheory.ProfCoh.PreClassFormation.inv_cohomologyCoresLE_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:36:01.353915+00:00
-- url     : https://prove2.me/submissions/7bc36ac2-240f-419d-861b-d820807244b3

import Mathlib
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Definitions.hex_b2.hex_08.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
import Theorems.hex_69.hex_a9.Thm_GroundTheory_ProfCoh_PreClassFormation_inv_cohomologyCoresLE_cohomologyResLE
import Theorems.hex_3b.hex_0f.Thm_GroundTheory_ProfCoh_PreClassFormation_cohomologyResLE_eq_of_inv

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
open GroundTheory.ProfCoh.PreClassFormation
variable [CompactSpace G] {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U)
namespace GroundTheory.ProfCoh.PreClassFormation
theorem _root_.solution (hVinj : Function.Injective (F.inv V)) {x : H2Open C V}
    (hx : ∃ y : H2Open C U, (V : Subgroup G).relIndex U • F.inv U y = F.inv V x) :
    F.inv U ((cohomologyCoresLE C hVU 2).hom x) = F.inv V x := by
  obtain ⟨y, hy⟩ := hx
  rw [← F.cohomologyResLE_eq_of_inv hVU hVinj hy]
  exact F.inv_cohomologyCoresLE_cohomologyResLE hVU y
end GroundTheory.ProfCoh.PreClassFormation
