-- Prove2me | solution 1 for GlobalTheory.ThetaLineDeriv.comp_mem_schA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:20:16.615978+00:00
-- url     : https://prove2.me/submissions/f3016006-8487-4825-adbc-0da8b6e2cabf

import Mathlib
import Definitions.hex_6b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenPtSubset
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Definitions.hex_2e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSummableMajorantRationalVectorsLocallyUnif
import Definitions.hex_79.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtThetaTransformHeisenbergRealLine
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_6f.hex_8d.Thm_GlobalTheory_BigNZ_Fam_mem
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_ad.hex_4b.Thm_GlobalTheory_FunObj_GivenAdm_CongM_add
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_0a.hex_b7.Thm_GlobalTheory_Per_IsFact_smul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaLineDeriv
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (realAd)
open scoped Matrix Classical
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ThetaLineDeriv
theorem _root_.solution {κ κ' : Type} [Fintype κ] [Fintype κ'] (σ : κ ≃ κ')
    {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) : (fun x : κ' → AF F => Φ (x ∘ σ)) ∈ schA F κ' := by
  induction hΦ using Submodule.span_induction with
  | mem Φ h =>
    obtain ⟨f, g, hg, rfl⟩ := h
    let A : (κ' → mixedEmbedding.mixedSpace F) ≃L[ℝ] (κ → mixedEmbedding.mixedSpace F) :=
      (LinearEquiv.funCongrLeft ℝ (mixedEmbedding.mixedSpace F) σ).toContinuousLinearEquiv
    let B : (κ' → Af F) ≃ₜ (κ → Af F) := (Homeomorph.piCongrLeft (Y := fun _ => Af F) σ).symm
    refine Submodule.subset_span ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f, g ∘ B,
      ⟨hg.1.comp_continuous B.continuous, hg.2.comp_homeomorph B⟩, ?_⟩
    rfl
  | zero => exact Submodule.zero_mem _
  | add Φ Ψ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul c Φ _ h => exact Submodule.smul_mem _ c h
end GlobalTheory.ThetaLineDeriv
