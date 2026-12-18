-- Prove2me | solution 1 for GlobalTheory.ThKZeroTermA.setIntegral_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T02:49:21.576553+00:00
-- url     : https://prove2.me/submissions/a69c3558-ce36-420b-93e0-64c80d7a0751

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_6d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAExistsNonzeroConstant
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_ThKZeroTermA_lcsc_UA
import Theorems.hex_35.hex_be.Thm_GlobalTheory_ThKZeroTermA_countable_ratU
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_b7.hex_b1.Thm_Formalism_FrobeniusOrbits_Decomp_restrict_smul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_ec.hex_6d.Thm_GlobalTheory_AbLaw_SecOnR_restrict_smul
import Theorems.hex_c2.hex_62.Thm_GlobalTheory_AdelicSvN_Realised_mul
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_6c.hex_1d.Thm_GlobalTheory_DoubleCosetComm_InDC_mul
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_20.hex_fe.Thm_GlobalTheory_GaugeEx_HermMod_Scales_mul
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_89.hex_a7.Thm_GlobalTheory_MixedModel_LinRealised_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_OddRank_Ex_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_Phase_IsMu_mul
import Theorems.hex_7e.hex_b4.Thm_GlobalTheory_Phase_Ph_mul
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_cd.hex_c4.Thm_GlobalTheory_RatAut_IsRat_mul
import Theorems.hex_c8.hex_8c.Thm_GlobalTheory_RatAut_IsScalar_mul
import Theorems.hex_f0.hex_0c.Thm_GlobalTheory_RatWeilOp_HasOp_mul
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_39.hex_45.Thm_GlobalTheory_StepLaw_ResAt_mul
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_StepLaw_UnrOff_mul
import Theorems.hex_de.hex_15.Thm_GlobalTheory_SympGen_Sp_mul
import Theorems.hex_35.hex_25.Thm_GlobalTheory_ThetaDenom_IsMulInt_mono
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_7d.hex_97.Thm_GlobalTheory_UnitaryVol_countable_ratU
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_VacuumScalar_UnitAt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThKZeroTermA
open scoped ENNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThKZeroTermA
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (μ μ₁ : Measure (UA σ J))
    (hμ : μ.IsHaarMeasure) (hμ₁ : μ₁.IsHaarMeasure) :
    ∃ c : ℝ, 0 < c ∧ ∀ D D₁ : Set (UA σ J), IsFundamentalDomain (ratU σ J) D μ →
      IsFundamentalDomain (ratU σ J) D₁ μ₁ → ∀ f : UA σ J → ℂ, (∀ γ ∈ ratU σ J, ∀ g, f (γ * g) = f g) →
        ∫ g in D, f g ∂μ = (c : ℂ) * ∫ g in D₁, f g ∂μ₁ := by
  obtain ⟨h1, h2⟩ := lcsc_UA σ J
  haveI := countable_ratU σ J
  haveI : BorelSpace (UA σ J) := ⟨rfl⟩
  letI : MeasurableSpace (ratU σ J) := ⊤
  haveI : MeasurableSMul (ratU σ J) (UA σ J) :=
    { measurable_const_smul := fun γ => by
        have : (fun x : UA σ J => γ • x) = fun x => (γ : UA σ J) * x := rfl
        rw [this]; exact (continuous_const.mul continuous_id).measurable
      measurable_smul_const := fun x => measurable_from_top }
  haveI : SMulInvariantMeasure (ratU σ J) (UA σ J) μ₁ :=
    ⟨fun γ A _ => by
      have : (fun x : UA σ J => γ • x) = fun x => (γ : UA σ J) * x := rfl
      rw [this]; exact measure_preimage_mul μ₁ (γ : UA σ J) A⟩
  obtain ⟨c, he, hpos⟩ : ∃ c : ℝ≥0, μ = (c : ℝ≥0∞) • μ₁ ∧ 0 < c :=
    ⟨_, Measure.isMulLeftInvariant_eq_smul μ μ₁, Measure.haarScalarFactor_pos_of_isHaarMeasure μ μ₁⟩
  refine ⟨(c : ℝ), by exact_mod_cast hpos, fun D D₁ hD hD₁ f hf => ?_⟩
  subst he
  have hD' : IsFundamentalDomain (ratU σ J) D μ₁ :=
    hD.mono (Measure.absolutelyContinuous_smul (by exact_mod_cast hpos.ne'))
  rw [Measure.restrict_smul, integral_smul_measure, hD'.setIntegral_eq hD₁ fun γ x => hf γ γ.2 x,
    ENNReal.coe_toReal, Complex.real_smul]
end GlobalTheory.ThKZeroTermA
