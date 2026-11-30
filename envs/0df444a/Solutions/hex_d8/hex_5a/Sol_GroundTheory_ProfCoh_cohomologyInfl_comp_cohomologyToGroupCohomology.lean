-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyInfl_comp_cohomologyToGroupCohomology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:39:11.174596+00:00
-- url     : https://prove2.me/submissions/3abb005e-7c05-4e60-b61d-2905c0830ac8

import Mathlib
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Theorems.hex_5f.hex_c4.Thm_P2M_GroundTheory_ProfCoh_cohomologyInfl_comp_homologyMap_cochainsComplex__b1b551a7bbcd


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
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    cohomologyInfl A N n ≫ cohomologyToGroupCohomology A n =
      cohomologyToGroupCohomology (A.quotientToInvariants N) n ≫
        groupCohomology.map (QuotientGroup.mk' N) (Rep.ofHom (A.ρ.quotientToInvariants_lift N)) n :=
  cohomologyInfl_comp_homologyMap_cochainsComplexι A N n
end GroundTheory.ProfCoh
