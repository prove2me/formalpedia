-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_SymB_symmetricBundle_eb39724fa915
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:20:59.091363+00:00
-- url     : https://prove2.me/submissions/41d38e83-b426-4cbf-aac6-1866c769a3cd

import Mathlib
import Definitions.hex_7b.hex_09.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_IsPolarisationOfRelAmple
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NearIsIsoOfIsProperOfFinitePresentation
import Definitions.hex_3f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfFibres
import Definitions.hex_1e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeneratorExtendsFromGenericFibreValuationRing
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelExtensionOverDvr
import Definitions.hex_3e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymTranslate
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_5b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_StrictModelTranslatesTwistCompatible
import Definitions.hex_58.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RigidifiedSymDescendToSubring
import Definitions.hex_a4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationIntegersRankOneStatement
import Definitions.hex_7e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HenselianAlgClosedResidueStatement
import Definitions.hex_61.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GenericPointOpenImmersionStatement
import Definitions.hex_0b.hex_56.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SectionThroughClosedPointStatement
import Definitions.hex_b4.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PicardMayerVietorisExtendStatement
import Definitions.hex_c8.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PicardGenericFibreInjectiveStatement
import Definitions.hex_6a.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PicardGenericTrivialNearSpecialStatement
import Definitions.hex_6f.hex_91.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelAmpleOfSamePolarizationStatement
import Definitions.hex_95.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelAmpleOfCls
import Theorems.hex_9c.hex_3d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_SymB_pic_inj_4535f7a9ee3c
import Theorems.hex_d4.hex_72.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_SymB_pull_sq_lam_dbd6d60b08fa
import Theorems.hex_ec.hex_1b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_SymB_isPullback_sq_0a8fcd531f0a
import Theorems.hex_c5.hex_82.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_SymB_inv_pull_25e1cd1c7ace
import Theorems.hex_a4.hex_9d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_SymB_near_0c24554ab70c
import Theorems.hex_07.hex_ea.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_SymB_extend_9b2a6235e01a
import Theorems.hex_bd.hex_7c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_SymB_relAmple_of_cls_47448150bd60
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_1f.hex_de.Thm_GlobalTheory_AbDual_IsDual_eq_one
import Theorems.hex_20.hex_80.Thm_GlobalTheory_AbDual_principalPol_selfDual
import Theorems.hex_ca.hex_00.Thm_GlobalTheory_AbDual_triv_ev_iff
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_4a.hex_b1.Thm_GlobalTheory_BundleForm_lam_comm
import Theorems.hex_23.hex_1d.Thm_GlobalTheory_CatCoh_Desc_IsSec_extend
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_df.hex_93.Thm_GlobalTheory_CechPic_lam_comm
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_78.hex_c5.Thm_GlobalTheory_CubicalFibreAmple_relAmple_of_fibres
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_69.hex_da.Thm_GlobalTheory_DeRham_IsPolForm_pull_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_dc.hex_c8.Thm_GlobalTheory_FibreAmple_relAmple_of_fibres
import Theorems.hex_f8.hex_36.Thm_GlobalTheory_FieldModel_isPullback_sq
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_20.hex_82.Thm_GlobalTheory_FrameEval_ChartCover_near
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ea.hex_9c.Thm_GlobalTheory_Frames_ChartCover_near
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_68.hex_6a.Thm_GlobalTheory_GrpDescent_isPullback_sq
import Theorems.hex_10.hex_c1.Thm_GlobalTheory_GrpSpread_isPullback_sq
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_15.hex_88.Thm_GlobalTheory_IsFreeAction_eq_one
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_85.hex_a2.Thm_GlobalTheory_PolProd_rigidified_iff
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_95.hex_ea.Thm_GlobalTheory_PolSpread_sym_of_cls
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_a4.hex_d6.Thm_GlobalTheory_RiemannExists_exists_sym_translate
import Theorems.hex_26.hex_f8.Thm_GlobalTheory_RigSymSubring_cls_of_sym
import Theorems.hex_bd.hex_0d.Thm_GlobalTheory_RigSymSubring_rigidified_iff
import Theorems.hex_56.hex_f6.Thm_GlobalTheory_RigSymSubring_sym_of_cls
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_44.hex_4c.Thm_GlobalTheory_SS_StalkDer_extend
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_0a.hex_d7.Thm_GlobalTheory_T_henselian_alg_closed_residue
import Theorems.hex_64.hex_54.Thm_GlobalTheory_T_rel_ample_of_same_polarization
import Theorems.hex_fe.hex_50.Thm_GlobalTheory_T_valuation_integers_rank_one
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_08.hex_15.Thm_GlobalTheory_ThetaExtend_kTriv_of_lam
import Theorems.hex_e6.hex_4c.Thm_GlobalTheory_ThetaExtend_pic_local
import Theorems.hex_af.hex_ba.Thm_GlobalTheory_ThetaFn_IsPullConst_eq_one
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_e9.hex_b8.Thm_GlobalTheory_ThickIso_lam_comm
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_ad.hex_19.Thm_GlobalTheory_Vert_VertDiv_cls_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_fa.hex_9e.Thm_GlobalTheory_forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_3b.hex_3b.Thm_ReciprocityTheory_L2DbarEstimates_F_extend
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_pull



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase (IsPrincipalPol sqToBase)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Zarhin GlobalTheory.CompanionTheory.Hypotheses₂.Zarhin.SymB
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Zarhin.SymB
theorem _root_.solution (hD : GlobalTheory.Published.DualAbelianScheme) (hC : GlobalTheory.Published.CubeTheorem) : SymmetricBundleSt := by
  intro C _ _ v R _ _ hv A _ hA c hc
  obtain ⟨_, _, _, _⟩ := GlobalTheory.T.valuation_integers_rank_one C v R hv
  obtain ⟨hH, hk⟩ := GlobalTheory.T.henselian_alg_closed_residue C R
  haveI := hA.comm
  have hs₀ := hA.smooth
  have hp₀ := hA.proper
  have hc₀ := hA.geomConnected
  have hg := isGrpPullback_pullback A (spMap (algebraMap R C))
  have hB := PolPull.isAbelianScheme_of_isGrpPullback hA hg
  obtain ⟨L₀, hL₀, ha₀, hk₀, e₀⟩ := hc.2.2 C (spMap (algebraMap R C))
  obtain ⟨L', hL', -, hs', ha', -, hl'⟩ := RiemannExists.exists_sym_translate C _ hB L₀ hL₀ ha₀ hk₀
  have eK : pull (sqToBase A (spMap (algebraMap R C))) c = lam (cls L' hL') (fst _ _) (snd _ _) := e₀.trans hl'.symm
  obtain ⟨p, hp⟩ := extend C R A hA (cls L' hL') (near C R A hA c (cls L' hL') eK)
  obtain ⟨L, hL, rfl⟩ := cls_surj p

  have s₂ : Smooth (A ⊗ A).hom := by
    change Smooth (pullback.fst A.hom A.hom ≫ A.hom); infer_instance
  have p₂ : IsProper (A ⊗ A).hom := by
    change IsProper (pullback.fst A.hom A.hom ≫ A.hom); infer_instance
  have c₂ : GeometricallyConnected (A ⊗ A).hom := by
    change GeometricallyConnected (pullback.fst A.hom A.hom ≫ A.hom)
    exact GeometricallyConnected.comp _ _
  have gi := GlobalTheory.forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
  have hsq := isPullback_sq A (spMap (algebraMap R C))
  have hlam : lam (cls L hL) (fst A A) (snd A A) = c := by
    rw [← sub_eq_zero]
    refine pic_inj hsq s₂ inferInstance (gi _ _ _ s₂ c₂) _ ?_
    rw [map_sub, pull_sq_lam, hp, eK, sub_self]
  have hsym : Out.Sym A L := by
    refine GlobalTheory.RigSymSubring.sym_of_cls hL ?_
    rw [← sub_eq_zero]
    refine pic_inj hg.1 hs₀ inferInstance (gi _ _ _ hs₀ hc₀) _ ?_
    have e := inv_pull A (spMap (algebraMap R C))
    rw [map_sub, ← pull_comp, e, pull_comp, hp, GlobalTheory.RigSymSubring.cls_of_sym hL' hs', sub_self]
  obtain ⟨P, hP, ePc, hPd⟩ := GlobalTheory.AbDual.principalPol_selfDual hD hC _ A hA c hc
  have hkt : Out.KTriv A L := by
    refine GlobalTheory.ThetaExtend.kTriv_of_lam hL hP (ePc.trans hlam.symm) fun T x hx ↦ ?_
    have ev : ∀ {Y : Over (Sp R)} (a b : Y ⟶ A), evc hP a b = lam (cls L hL) a b := fun a b ↦ by
      rw [evc, ePc, ← hlam, pull_lam, lift_fst, lift_snd]
    refine hPd.eq_one x ((triv_ev_iff hP _ _).2 ?_)
    rw [ev, lam_comm, ← ev]
    exact (triv_ev_iff hP _ _).1 hx
  refine ⟨L, hL, (GlobalTheory.RigSymSubring.rigidified_iff hL).2 (GlobalTheory.ThetaExtend.pic_local _), hsym, ?_, hkt, hlam.symm⟩
  have hLaws : Out.Laws := GlobalTheory.firstFiveLaws.1
  refine GlobalTheory.FibreAmple.relAmple_of_fibres hLaws R C A hA L hL ?_ ?_
  · exact relAmple_of_cls _ (pull_isLB hL _) hL' ((cls_pull hL _ _).trans hp) ha'
  · obtain ⟨L₁, hL₁, a₁, k₁, e₁⟩ := hc.2.2 (IsLocalRing.ResidueField R) (spMap (IsLocalRing.residue R))
    have hB' := PolPull.isAbelianScheme_of_isGrpPullback hA (isGrpPullback_pullback A (spMap (IsLocalRing.residue R)))
    refine GlobalTheory.T.rel_ample_of_same_polarization _ _ hB' _ L₁ (pull_isLB hL _) hL₁ a₁ k₁ ?_
    rw [cls_pull hL, ← pull_sq_lam, hlam, e₁]
end GlobalTheory.CompanionTheory.Hypotheses₂.Zarhin.SymB
