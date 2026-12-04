-- Prove2me | solution 1 for GroundTheory.ProfCoh.map_invariantsMap_braiding_map_invariantsTensorHom_cupH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:23:40.318503+00:00
-- url     : https://prove2.me/submissions/80b1a55a-2788-4147-97e7-ccb70e8b44a6

import Mathlib
import Definitions.hex_97.hex_cf.Def_GroundTheory_ProfiniteCohomology_CupProducts_GroupCohomology
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Theorems.hex_35.hex_bb.Thm_GroundTheory_ProfCoh_invariantsTensorHom_braiding
import Theorems.hex_b4.hex_bf.Thm_GroundTheory_GroupCoh_map_braiding_cupH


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
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (N : Subgroup G) [N.Normal]
omit [TopologicalSpace G] [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {A B : Rep.{u} k G} {p q n : ℕ}
    (h : p + q = n) (h' : q + p = n) (x : groupCohomology (A.quotientToInvariants N) p)
    (y : groupCohomology (B.quotientToInvariants N) q) :
    groupCohomology.map (MonoidHom.id _) (invariantsMap N (β_ A B).hom) n
        (groupCohomology.map (MonoidHom.id _) (invariantsTensorHom A B N) n
          (GroundTheory.GroupCoh.cupH h x y)) =
      (-1 : k) ^ (p * q) • groupCohomology.map (MonoidHom.id _) (invariantsTensorHom B A N) n
        (GroundTheory.GroupCoh.cupH h' y x) := by
  rw [← ConcreteCategory.comp_apply, ← groupCohomology.map_id_comp, ← invariantsTensorHom_braiding,
    groupCohomology.map_id_comp, ConcreteCategory.comp_apply, GroundTheory.GroupCoh.map_braiding_cupH h h',
    map_smul]
end GroundTheory.ProfCoh
