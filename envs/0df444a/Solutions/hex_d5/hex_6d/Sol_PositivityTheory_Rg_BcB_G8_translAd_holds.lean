-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.G8.translAd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:24:03.408343+00:00
-- url     : https://prove2.me/submissions/25b53614-187a-4349-ae96-bdf2c2ea02b7

import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_3a.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PTranslAd
import Theorems.hex_e2.hex_e1.Thm_PositivityTheory_Rg_BcB_G8_translad_map_PhiU
import Theorems.hex_86.hex_89.Thm_PositivityTheory_Rg_BcB_G8_translad_central
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3e.hex_ad.Thm_PositivityTheory_Rg_BcB_G8_thetaGL_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
namespace PositivityTheory.Rg.BcB.G8
theorem _root_.solution : TranslAd := by
  intro E _ _ _ n u hu g
  have hz := GeneralLinearGroup.map_center_le (algebraMap E (Ad E)) (translad_central E n u hu)
  rw [Subgroup.mem_comap, map_mul, map_inv, translad_map_PhiU] at hz
  have hr : ratGL E n u = GeneralLinearGroup.map (algebraMap E (Ad E)) u := rfl
  rw [hr, thetaGL_eq]
  change PhiU n (Ad E) * thetaR (conjAd E) n g * (PhiU n (Ad E))⁻¹ =
    GeneralLinearGroup.map (algebraMap E (Ad E)) u * thetaR (conjAd E) n g *
      (GeneralLinearGroup.map (algebraMap E (Ad E)) u)⁻¹
  have hcomm := Subgroup.mem_center_iff.mp hz (thetaR (conjAd E) n g)
  generalize thetaR (conjAd E) n g = T at hcomm ⊢
  generalize GeneralLinearGroup.map (algebraMap E (Ad E)) u = U at hcomm ⊢
  generalize PhiU n (Ad E) = P at hcomm ⊢
  calc P * T * P⁻¹ = U * ((U⁻¹ * P) * T) * (U⁻¹ * P)⁻¹ * U⁻¹ := by group
    _ = U * (T * (U⁻¹ * P)) * (U⁻¹ * P)⁻¹ * U⁻¹ := by rw [hcomm]
    _ = U * T * U⁻¹ := by group
end PositivityTheory.Rg.BcB.G8
