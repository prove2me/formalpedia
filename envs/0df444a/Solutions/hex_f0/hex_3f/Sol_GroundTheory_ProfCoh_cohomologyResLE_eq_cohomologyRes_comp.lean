-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyResLE_eq_cohomologyRes_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:19:32.720304+00:00
-- url     : https://prove2.me/submissions/e5a9f111-5532-468e-8716-c4abeb4c0eab

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Theorems.hex_55.hex_ff.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_congr
import Theorems.hex_9e.hex_f3.Thm_GroundTheory_ProfCoh_cohomologyResLE_comp
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GroundTheory.ProfCoh.cohomologyResLE_comp

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable {U V : Subgroup G} (h : V ≤ U)
variable (A : Rep.{u} k G)
variable [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    cohomologyResLE A h n = cohomologyRes (Rep.res U.subtype A) (V.subgroupOf U) n ≫
      cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom
        (continuous_subgroupOfEquivOfLe_symm h) (resSubgroupOfHom h A) n := by
  rw [cohomologyRes, ← cohomologyMapAlong_comp]
  exact cohomologyMapAlong_congr _ _ _ _ (by ext; rfl) (fun _ => rfl) n
end GroundTheory.ProfCoh
