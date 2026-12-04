-- Prove2me | solution 1 for GroundTheory.ProfCoh.unitsInfl_two_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:26:18.807092+00:00
-- url     : https://prove2.me/submissions/fe3239a1-e81c-40cf-b7f6-a8a3b9a67dbf

import Mathlib
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Theorems.hex_1b.hex_04.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_galFixing
import Theorems.hex_9a.hex_c7.Thm_GroundTheory_ProfCoh_unitsInfl_eq
import Theorems.hex_f0.hex_88.Thm_GroundTheory_GroupCoh_inflation_two_injective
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
open CategoryTheory CategoryTheory.Limits
universe u
variable (K F M : Type u) [Field K] [Field F] [Field M] [Algebra K F] [Algebra K M] [Algebra F M]
  [IsScalarTower K F M]
variable [Normal K F]
variable [FiniteDimensional K M] [IsGalois K M]
namespace GroundTheory.ProfCoh
theorem _root_.solution : Function.Injective (unitsInfl K F M 2).hom := by
  rw [unitsInfl_eq, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact (GroundTheory.GroupCoh.inflation_two_injective (A := galUnits.{u} K M) (S := galFixing K F M)
    (isZero_groupCohomology_one_galFixing K F M)).comp
    ((ModuleCat.mono_iff_injective _).1 inferInstance)
end GroundTheory.ProfCoh
