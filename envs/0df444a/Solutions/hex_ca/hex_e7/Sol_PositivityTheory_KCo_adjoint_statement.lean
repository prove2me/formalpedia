-- Prove2me | solution 1 for PositivityTheory.KCo.adjoint_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:45:24.493662+00:00
-- url     : https://prove2.me/submissions/2348c0d2-2a43-4d97-93ff-527fc566bf06

import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictDef
import Definitions.hex_ca.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ActEEqOfConjRelated
import Definitions.hex_79.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_HermitianCharacters_SelfDualLatticeFiltrationCharacter
import Definitions.hex_4c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_WeilRepresentationThetaEquivariance
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ec.hex_d0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDictAd
import Theorems.hex_e9.hex_dd.Thm_PositivityTheory_KCo_ad_heis
import Theorems.hex_f4.hex_c7.Thm_PositivityTheory_KCo_ad_rest
import Theorems.hex_85.hex_a0.Thm_PositivityTheory_KCo_ad_act
import Theorems.hex_45.hex_d2.Thm_PositivityTheory_KCo_indep_at
import Theorems.hex_a4.hex_9e.Thm_PositivityTheory_KCo_lDiag_box_ne
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_5a.hex_04.Thm_GlobalTheory_CompanionTheory_AdeleCharLocal_char_nontrivial_at_every_place
import Theorems.hex_fd.hex_2d.Thm_GlobalTheory_CompanionTheory_AdelicHeis_pure_mem
import Theorems.hex_25.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_SvN_isCharAF_of_isStd
import Theorems.hex_18.hex_ab.Thm_GlobalTheory_DiagForm_lDiag_adm
import Theorems.hex_50.hex_56.Thm_GlobalTheory_DiagForm_lDiag_schr
import Theorems.hex_e9.hex_b7.Thm_GlobalTheory_FockIndep_pure_mem
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_76.hex_12.Thm_GlobalTheory_SW_TensLat_pure_mem
import Theorems.hex_7d.hex_65.Thm_GlobalTheory_SchwartzBox_boxFun_mem_schA
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_81.hex_ed.Thm_PositivityTheory_Member_ZakTransform_cont_at
import Theorems.hex_29.hex_82.Thm_PositivityTheory_Member_ZakTransform_good_std
import Theorems.hex_c0.hex_d8.Thm_PositivityTheory_Member_ZakTransform_indep_pure
import Theorems.hex_e8.hex_9d.Thm_PositivityTheory_Member_ZakTransform_pure_mem
import Theorems.hex_60.hex_23.Thm_PositivityTheory_Member_ZakTransform_pure_update
import Theorems.hex_4c.hex_12.Thm_PositivityTheory_Member_ZakTransform_stdF_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open PositivityTheory.Member.ZakTransform GlobalTheory.CompanionTheory.Ar.SvN GlobalTheory.EmbChart
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {v : Pl F}
attribute [local instance] GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele
  GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField GlobalTheory.DiagForm.measAf GlobalTheory.DiagForm.borelAf
open Classical
namespace PositivityTheory.KCo
theorem _root_.solution : AdSt where
  psi F _ _ ψ h := by
    have hA := isCharAF_of_isStd h
    obtain ⟨x₀, hx₀⟩ := hA.2.2.2
    refine ⟨fun e => hx₀ (by rw [e]; rfl), fun v => ⟨hA.1.comp cont_at, fun e => ?_⟩⟩
    obtain ⟨y, hy⟩ := ((GlobalTheory.CompanionTheory.AdeleCharLocal.char_nontrivial_at_every_place F ψ hA).1 v).2
    exact hy (DFunLike.congr_fun e y)
  Heisenberg₂ F _ _ κ _ ψ v w hw φ := ad_heis ψ w hw φ
  rest F _ _ κ _ v r φ₀ _ hne hr φ hφ := ad_rest r φ₀ hne hr φ hφ
  act F _ _ κ _ ψ hψ v T s L L' sv := ad_act ψ hψ T s L L' sv
  diag F _ _ κ _ ψ v := by
    obtain ⟨f, hf⟩ := lDiag_box_ne (F := F) (κ := κ)
    have hi := indep_pure (v := v) f (stdF (F := F) κ)
    have e : tens (evFin F v) (stdF κ v) (pure f (Function.update (stdF κ) v 1)) = pure f (stdF κ) := by
      rw [← pure_update f (good_std (F := F) (κ := κ)).2, Function.update_eq_self]
    have hm := pure_mem f (good_std (F := F) (κ := κ))
    refine ⟨_, GlobalTheory.DiagForm.lDiag_adm, fun x y Φ hΦ => GlobalTheory.DiagForm.lDiag_schr ψ x y hΦ, stdF κ v, stdF_mem v,
      pure f (Function.update (stdF κ) v 1), ⟨indep_at hi, e ▸ hm⟩, ⟨fun x z hz => ?_, ?_⟩, e ▸ hf⟩
    · have h1 := indep_at hi (x ∘ Sum.inl) (z ∘ Sum.inl) fun u hu => funext fun i => congrFun (hz u hu) _
      have h2 := indep_at hi (x ∘ Sum.inr) (z ∘ Sum.inr) fun u hu => funext fun i => congrFun (hz u hu) _
      exact congrArg₂ (· * ·) h1 h2
    · have := GlobalTheory.SchwartzBox.boxFun_mem_schA F κ κ _ hm _ hm
      rw [← e] at this
      convert this using 1
      funext x
      exact mul_mul_mul_comm _ _ _ _
end PositivityTheory.KCo
