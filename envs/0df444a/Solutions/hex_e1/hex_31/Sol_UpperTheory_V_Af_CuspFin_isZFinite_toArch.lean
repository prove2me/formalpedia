-- Prove2me | solution 1 for UpperTheory.V.Af.CuspFin.isZFinite_toArch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:23:50.212603+00:00
-- url     : https://prove2.me/submissions/ee9f73a4-636c-414a-90f6-459da69da0b9

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_eb.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsArchSmoothOfContDiffChart
import Definitions.hex_4b.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConstantTermEqZeroOfIsCuspidal
import Definitions.hex_bf.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsKFiniteTotallyRealModelOfIsKFinite
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ModerateGrowthTotallyRealModelOfModerateGrowth
import Definitions.hex_4a.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MapCenterEnvelopingProductGLMemCapelliAlgebra
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_ExistsZalgOfCenterU
import Theorems.hex_1a.hex_12.Thm_UpperTheory_V_Af_CuspFin_exists_Zalg_of_centerU
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep UpperTheory.V GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CuspFin
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : ℕ}
namespace UpperTheory.V.Af.CuspFin
theorem _root_.solution {φ : TR.Sm F a}
    (h : FiniteDimensional ℂ (Submodule.span ℂ ((fun z : Module.End ℂ (TR.Sm F a) => z φ) '' TR.Zalg F a))) :
    IsZFinite (toArch F a φ) := by
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ
    ((fun z : Module.End ℂ (TR.Sm F a) => z φ) '' TR.Zalg F a)).map (toArch F a)) (Submodule.span_le.2 ?_)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨z', h1, h2⟩ := exists_Zalg_of_centerU hz
  exact ⟨_, Submodule.subset_span ⟨z', h1, rfl⟩, (h2 φ).symm⟩
end UpperTheory.V.Af.CuspFin
