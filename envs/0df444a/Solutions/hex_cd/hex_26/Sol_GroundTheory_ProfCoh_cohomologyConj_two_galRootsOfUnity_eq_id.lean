-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyConj_two_galRootsOfUnity_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:31.926483+00:00
-- url     : https://prove2.me/submissions/520c4a54-faf5-43e8-81fc-4068d51fbd7e

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_6a.hex_fa.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_SubsingletonCohomologyOneGalUnitsSubgroupOf
import Theorems.hex_fd.hex_ed.Thm_GroundTheory_ProfCoh_ClassFormation_cohomologyConj_two_eq_id
import Theorems.hex_85.hex_e2.Thm_GroundTheory_ProfCoh_kummerSequenceResRes_shortExact
import Theorems.hex_a5.hex_0f.Thm_GroundTheory_ProfCoh_subsingleton_cohomology_one_galUnits_subgroupOf
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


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
variable {K Ksep : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {l : ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hl : (l : K) ≠ 0) {U V : OpenSubgroup Gal(Ksep/K)}
    (h : V ≤ U) [((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).Normal] (g : (U : Subgroup Gal(Ksep/K))) :
    cohomologyConj (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep l))
      ((V : Subgroup Gal(Ksep/K)).subgroupOf U) 2 g = 𝟙 _ := by
  set N := (V : Subgroup Gal(Ksep/K)).subgroupOf U
  set f := (Rep.resFunctor (U : Subgroup Gal(Ksep/K)).subtype).map (kummerSequence K Ksep l).f
  set fN := cohomologyMap ((Rep.resFunctor N.subtype).map f) 2
  have hinj : Function.Injective fN.hom :=
    cohomologyMap_f_injective_of_subsingleton (kummerSequenceResRes_shortExact hl _ N) 1
      (subsingleton_cohomology_one_galUnits_subgroupOf h)
  have hnat := cohomologyConj_naturality (Rep.res (U : Subgroup Gal(Ksep/K)).subtype
    (galRootsOfUnity.{0} K Ksep l)) N f 2 g
  refine ModuleCat.hom_ext (LinearMap.ext fun y => hinj ?_)
  have e1 : (cohomologyConj (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galUnits.{0} K Ksep)) N 2 g).hom
      (fN.hom y) = fN.hom ((cohomologyConj (Rep.res (U : Subgroup Gal(Ksep/K)).subtype
        (galRootsOfUnity.{0} K Ksep l)) N 2 g).hom y) :=
    congrArg (fun φ => φ.hom y) hnat
  have e2 := congrArg (fun φ => φ.hom (fN.hom y))
    ((localClassFormationOfIsSepClosure K Ksep).cohomologyConj_two_eq_id h g)
  exact e1.symm.trans (e2.trans rfl)
end GroundTheory.ProfCoh
