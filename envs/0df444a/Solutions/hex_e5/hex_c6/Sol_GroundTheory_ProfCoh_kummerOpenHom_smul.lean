-- Prove2me | solution 1 for GroundTheory.ProfCoh.kummerOpenHom_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:11:56.078872+00:00
-- url     : https://prove2.me/submissions/77c56dd5-1bfd-402a-a1c0-8eb16c6b63a7

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_6a.hex_fa.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_SubsingletonCohomologyOneGalUnitsSubgroupOf
import Definitions.hex_ca.hex_9b.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveDefs
import Definitions.hex_28.hex_0e.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyKummer
import Theorems.hex_a8.hex_82.Thm_GroundTheory_ProfCoh_unitsInvariantsOpenEquiv_smul
import Theorems.hex_c3.hex_0e.Thm_P2M_GroundTheory_ProfCoh___H0Iso_inv_invariantsConj_1b1a77535a39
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
open CategoryTheory IntermediateField
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
  {U V : OpenSubgroup Gal(Ksep/K)} (h : V ≤ U) {l : ℕ} (hl : (l : K) ≠ 0)
variable [((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (g : (U : Subgroup Gal(Ksep/K)))
    (u : Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) :
    kummerOpenHom h hl (fixedFieldConjHom h g • u) =
      (cohomologyConj (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep l))
        ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))) 1 g).hom (kummerOpenHom h hl u) := by
  rw [kummerOpenHom_apply, kummerOpenHom_apply, unitsInvariantsOpenEquiv_smul]
  exact δ_H0Iso_inv_invariantsConj _ (shortExact_map_res (U : Subgroup Gal(Ksep/K))
    (kummerSequence_shortExact l hl)) g _
end GroundTheory.ProfCoh
