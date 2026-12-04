-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_eq_openSubgroupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:57.098553+00:00
-- url     : https://prove2.me/submissions/2cf3fb31-efff-439c-a3ce-9127c14f7162

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality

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
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
omit [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (U : OpenSubgroup G) (W : OpenSubgroup (U : Subgroup G)) :
    ∃ V : OpenSubgroup G, V ≤ U ∧ W = openSubgroupOf U V := by
  let V : OpenSubgroup G :=
    { toSubgroup := (W : Subgroup (U : Subgroup G)).map (U : Subgroup G).subtype
      isOpen' := by
        change IsOpen (Subtype.val '' (W : Set (U : Subgroup G)))
        exact U.isOpen.isOpenMap_subtype_val _ W.isOpen }
  refine ⟨V, fun x hx => ?_, ?_⟩
  · exact Subgroup.map_subtype_le (W : Subgroup (U : Subgroup G)) hx
  · apply OpenSubgroup.toSubgroup_injective
    change (W : Subgroup (U : Subgroup G)) =
      ((W : Subgroup (U : Subgroup G)).map (U : Subgroup G).subtype).subgroupOf U
    exact (Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _) _).symm
end GroundTheory.ProfCoh
