-- Prove2me | solution 1 for GroundTheory.ProfCoh.ClassFormation.subsingleton_groupCohomology_three_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:39:16.588355+00:00
-- url     : https://prove2.me/submissions/a4763d5d-258a-40d6-a151-cf03bf89d762

import Mathlib
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_c3.hex_80.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_TateThree
import Definitions.hex_72.hex_6f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_FormationThree
import Theorems.hex_0f.hex_42.Thm_GroundTheory_ProfCoh_exists_openSubgroup_subgroupOf_eq
import Theorems.hex_4c.hex_d9.Thm_GroundTheory_ProfCoh_ClassFormationAt_tate_hypotheses
import Theorems.hex_a0.hex_86.Thm_GroundTheory_ProfCoh_ClassFormation_tate_hypotheses
import Theorems.hex_7c.hex_7a.Thm_GroundTheory_ProfCoh_PreClassFormation_tate_hypotheses
import Theorems.hex_f9.hex_c9.Thm_GroundTheory_ProfCoh_subsingleton_groupCohomology_three_of_tate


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
open CategoryTheory Limits
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
variable {C : Rep.{0} (ULift.{0} ℤ) G} [IsDiscreteRep C] (F : ClassFormation C)
include F
namespace GroundTheory.ProfCoh
namespace ClassFormation
theorem _root_.solution (U : OpenSubgroup G)
    (N : Subgroup (U : Subgroup G)) [N.Normal] (hN : IsOpen (N : Set (U : Subgroup G))) :
    Subsingleton (groupCohomology
      ((Rep.res (U : Subgroup G).subtype C).quotientToInvariants N) 3) := by
  obtain ⟨V, hVU, rfl⟩ := exists_openSubgroup_subgroupOf_eq U N hN
  have : ((V : Subgroup G).subgroupOf U).FiniteIndex :=
    finiteIndex_openSubgroup (⟨_, hN⟩ : OpenSubgroup (U : Subgroup G))
  have : Finite ((U : Subgroup G) ⧸ (V : Subgroup G).subgroupOf U) :=
    Subgroup.finite_quotient_of_finiteIndex
  let : Fintype ((U : Subgroup G) ⧸ (V : Subgroup G).subgroupOf U) := Fintype.ofFinite _
  exact subsingleton_groupCohomology_three_of_tate _ (F.groupFundamentalClass U V)
    (fun S => (F.tate_hypotheses hVU S).1) (fun S => (F.tate_hypotheses hVU S).2.1)
    (fun S => (F.tate_hypotheses hVU S).2.2)
end ClassFormation
end GroundTheory.ProfCoh
