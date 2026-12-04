-- Prove2me | solution 1 for UpperTheory.V.Af.CuspFin.isAutomorphicForm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:06:38.015424+00:00
-- url     : https://prove2.me/submissions/b6a2c71d-e8d0-4af9-ab71-477cb2369ba1

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_eb.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsArchSmoothOfContDiffChart
import Definitions.hex_4b.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConstantTermEqZeroOfIsCuspidal
import Definitions.hex_bf.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsKFiniteTotallyRealModelOfIsKFinite
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ModerateGrowthTotallyRealModelOfModerateGrowth
import Definitions.hex_4a.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MapCenterEnvelopingProductGLMemCapelliAlgebra
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_ExistsZalgOfCenterU
import Theorems.hex_e1.hex_31.Thm_UpperTheory_V_Af_CuspFin_isZFinite_toArch
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_4e.hex_a4.Thm_UpperTheory_V_Fb_finEmb_eq
import Theorems.hex_50.hex_19.Thm_UpperTheory_isKFinite_totallyRealModel_of_isKFinite
import Theorems.hex_1b.hex_dc.Thm_UpperTheory_moderateGrowth_totallyRealModel_of_moderateGrowth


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
theorem _root_.solution {φ : TR.Sm F a} (h : TR.IsAutForm φ) : IsAutomorphicForm φ.1 where
  isLeftInvariant := h.left
  isSmooth := ⟨(toArch F a φ).2, fun g => Filter.eventually_of_mem
    (h.level.mem_nhds (show TR.finRep F a 1 φ = φ by rw [map_one]; rfl)) fun k hk => by
      rw [Fb.finEmb_eq]; exact congrFun (congrArg Subtype.val hk) g⟩
  isKFinite := UpperTheory.isKFinite_totallyRealModel_of_isKFinite F a φ h.level h.kfin
  isZFinite := isZFinite_toArch h.zfin
  hasModerateGrowth := UpperTheory.moderateGrowth_totallyRealModel_of_moderateGrowth F a φ h.left h.level h.growth
end UpperTheory.V.Af.CuspFin
