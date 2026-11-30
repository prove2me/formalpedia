-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyToGroupCohomology_one_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:38:23.007675+00:00
-- url     : https://prove2.me/submissions/4955230f-35cf-43a0-a5f4-4afce1462a2e

import Mathlib
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Theorems.hex_d7.hex_81.Thm_P2M_GroundTheory_ProfCoh_homology__succ_eq_zero_iff_e4b9472ff267
import Theorems.hex_29.hex_3d.Thm_P2M_GroundTheory_ProfCoh_homology__surjective_f0458ff33caf
import Theorems.hex_48.hex_7f.Thm_GroundTheory_ProfCoh_isLocallyConstant_cochain_zero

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
open CategoryTheory Limits groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    Function.Injective (cohomologyToGroupCohomology A 1).hom := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  obtain ⟨z, rfl⟩ := homologyπ_surjective (cochainsComplex A) 1 h
  have hh' : (HomologicalComplex.homologyMap (cochainsComplexι A) 1).hom
      (((cochainsComplex A).homologyπ 1).hom z) = 0 := hh
  rw [homologyMap_homologyπ_apply] at hh'
  obtain ⟨w, hw⟩ := (homologyπ_succ_eq_zero_iff _ 0 _).1 hh'
  rw [iCycles_cyclesMap_apply] at hw
  refine (homologyπ_succ_eq_zero_iff (cochainsComplex A) 0 z).2
    ⟨⟨w, isLocallyConstant_cochain_zero A w⟩, ?_⟩
  exact (ModuleCat.mono_iff_injective ((cochainsComplexι A).f 1)).1 inferInstance
    ((hom_f_d_apply (cochainsComplexι A) 0 1 _).trans hw)
end GroundTheory.ProfCoh
