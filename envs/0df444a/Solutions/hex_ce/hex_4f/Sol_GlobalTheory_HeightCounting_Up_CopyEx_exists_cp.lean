-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Up.CopyEx.exists_cp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T07:32:47.863705+00:00
-- url     : https://prove2.me/submissions/2967ec94-ac53-47ac-8ed4-7cf205c67fa1

import Mathlib
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DofOTw
import Definitions.hex_12.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaPsi
import Definitions.hex_59.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtTwistedPlaces
import Definitions.hex_0d.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThirdLevelOfGoodTwists
import Definitions.hex_3b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseLb2Transport
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_de.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L4_xLam
import Theorems.hex_a7.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx6_L4_xLam
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_8e.hex_e0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_int
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_e2.hex_04.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_int
import Theorems.hex_bb.hex_4a.Thm_Formalism_MainNotions_G_Joints_KP_br
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_DatumLaw_IsMul_int
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_Fc_RowL_elim
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_Fc_Row_elim
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ee.hex_b9.Thm_GlobalTheory_Mem_Col2_IdxEx_Rep_int
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_39.hex_94.Thm_GlobalTheory_TwistChoice_OverOnePair_trans
import Theorems.hex_ae.hex_c7.Thm_GlobalTheory_TwistChoice_SameExport_trans
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.CopyEx
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Rows Formalism.MainNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TwInputs.Move
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace GlobalTheory.HeightCounting.Up.CopyEx
theorem _root_.solution (D : D7) {R : Ranks} {H : Host R} {r : Rows.Data R} [NumberField r.LL] [StarRing r.LL]
    {L : IntermediateField ℚ r.LL} (N : NData R H r) (hR : D.R = R) (hH : HEq D.host H) (h1 : HEq D.nd.Om N.Om)
    (h2 : HEq D.nd.instOm N.instOm) (h3 : HEq D.nd.algOm N.algOm) (h4 : HEq D.nd.plOm N.plOm) (h5 : HEq D.nd.PlG N.PlG)
    (hE : IsEmpty N.Loc) (e : ↥L ≃+* ↥D.LL0)
    (hs : ∀ x y : L, (y : r.LL) = star (x : r.LL) → (e y : D.what₂.LL) = star (e x : D.what₂.LL)) :
    ∃ (X : NTw R H r L N) (Y : NExp R H r L N X) (_ : NTh R H r L N X Y)
      (br : ∀ (i : X.Tw) (w : PlE H), w ∈ placesOver H.E (X.l i) →
        LocBridge (X.l i) H.E N.Om (Dec (F := H.E) (N.plOm.1 w)) (X.O0 i)),
      (∀ (i : X.Tw) (w : PlE H) (hw : w ∈ placesOver H.E (X.l i)) (x : N.Om), x ∈ N.plOm.1 w ↔ ‖(br i w hw).j x‖ ≤ 1) ∧
        HEq D.ntwbr br ∧ Cp D e X Y := by
  subst hR
  subst hH
  have hP : HEq D.nd.finPlG N.finPlG :=
    Subsingleton.helim (congrArg (fun P : Fin 2 → Type => ∀ k, Fintype (P k)) (eq_of_heq h5)) _ _
  obtain @⟨nOm, ninstOm, nalgOm, nacOm, nplOm, nldat, nsha_eq, nLoc, nl, nlPrime, nj, nj_range, nmu, nw, nw_l, nmu_w,
    nw_tw, nlocs, nlocs_mem, nO, ninstO, ndomO, ndvrO, nalgO, nfinO, ntopO, ntrO, nO_adic, nO_complete, nembK,
    nembK_w, nX, nfinX, nneX, nT, nT_local, nT_sep, nMt, nacgMt, nmodMt, nfreeMt, nfinMt, nact, nact_inj, nprMt,
    nprMt_span, nprMt_lat, neig_ne, nchi, nchi_cont, nchi_def, nZ, nZgood, ns0, ns0_odd, ns0_two, nS, nQ,
    nSQ_split, nSQ_disj, nSQ_l, nS_def, nhT, nT_gen, ngam0, ngam0_mem, ngam0_gen, nchi_ram_Q, nBj, nacgBj, nmodBj,
    nfreeBj, nfinBj, ng_split, nPlG, nfinPlG, ncard_PlG, nlab, nlab_monic, nchiT, ncardG0g_eq⟩ := N
  obtain rfl : D.nd.Om = nOm := eq_of_heq h1
  obtain rfl : D.nd.instOm = ninstOm := eq_of_heq h2
  obtain rfl : D.nd.algOm = nalgOm := eq_of_heq h3
  obtain rfl : D.nd.plOm = nplOm := eq_of_heq h4
  obtain rfl : D.nd.PlG = nPlG := eq_of_heq h5
  obtain rfl : D.nd.finPlG = nfinPlG := eq_of_heq hP
  let N : NData D.R D.host r := @NData.mk _ _ _ D.nd.Om D.nd.instOm D.nd.algOm nacOm D.nd.plOm nldat nsha_eq nLoc nl nlPrime nj nj_range nmu nw nw_l nmu_w
    nw_tw nlocs nlocs_mem nO ninstO ndomO ndvrO nalgO nfinO ntopO ntrO nO_adic nO_complete nembK nembK_w nX nfinX
    nneX nT nT_local nT_sep nMt nacgMt nmodMt nfreeMt nfinMt nact nact_inj nprMt nprMt_span nprMt_lat neig_ne nchi
    nchi_cont nchi_def nZ nZgood ns0 ns0_odd ns0_two nS nQ nSQ_split nSQ_disj nSQ_l nS_def nhT nT_gen ngam0
    ngam0_mem ngam0_gen nchi_ram_Q nBj nacgBj nmodBj nfreeBj nfinBj ng_split D.nd.PlG D.nd.finPlG ncard_PlG nlab
    nlab_monic nchiT ncardG0g_eq
  have hE : IsEmpty N.Loc := hE
  let X : NTw D.R D.host r L N :=
    { D.ntw with
      emb0 := fun i => (D.ntw.emb0 i).comp e.toRingHom
      emb0b := fun i => (D.ntw.emb0b i).comp e.toRingHom
      restX_coefficientEmbedding_conj := fun i x y h => D.ntw.restX_coefficientEmbedding_conj i _ _ (hs x y h)
      twOf := fun a => hE.elim a
      twSide := fun a => hE.elim a
      twOf_l := fun a => hE.elim a
      twist₂ := fun a => hE.elim a
      twO_emb := fun a => hE.elim a
      psiL := fun a => hE.elim a
      psiL_ord := fun a => hE.elim a
      psiL_open := fun a => hE.elim a
      psiL_anti := fun a => hE.elim a
      psiL_ram := fun a => hE.elim a
      psiL_l := fun a => hE.elim a
      chi_tw := fun a => hE.elim a }
  let Y : NExp D.R D.host r L N X :=
    { D.nexp with
      eLL0 := fun g => e.symm (D.nexp.eLL0 g)
      eAlg_def := fun i b g => by
        refine (D.nexp.eAlg_def i b g).trans ?_
        cases b
        · exact congrArg (fun z => IsFractionRing.map (D.ntw.O_inj i) (D.ntw.emb0b i z)) (e.apply_symm_apply _).symm
        · exact congrArg (fun z => IsFractionRing.map (D.ntw.O_inj i) (D.ntw.emb0 i z)) (e.apply_symm_apply _).symm }
  let T : NTh D.R D.host r L N X Y := { D.nth with }
  refine ⟨X, Y, T, D.ntwbr, D.ntwbr_ind, HEq.rfl, ?_⟩
  exact {
    xcc := HEq.rfl
    xTw := HEq.rfl
    xl := HEq.rfl
    fixedFieldTransport_baseIntegerRing_heq := HEq.rfl
    fixedFieldTransport_baseIntegerCommRing_heq := HEq.rfl
    fixedFieldTransport_baseIntegerAlgebra_heq := HEq.rfl
    fixedFieldTransport_baseIntegerTopology_heq := HEq.rfl
    xO := HEq.rfl
    xcrO := HEq.rfl
    xalgO := HEq.rfl
    xOk := HEq.rfl
    xcrOk := HEq.rfl
    xalgOk := HEq.rfl
    xzk := HEq.rfl
    xpD := HEq.rfl
    xchi1 := HEq.rfl
    xSig := HEq.rfl
    xfinSig := HEq.rfl
    xjS := HEq.rfl
    xside := HEq.rfl
    xrhoS := HEq.rfl
    fixedFieldTransport_initialPlaceSet_heq := HEq.rfl
    xhEig := HEq.rfl
    xLam := HEq.rfl
    xsideL := HEq.rfl
    xRCG := HEq.rfl
    xgrpRCG := HEq.rfl
    xfinRCG := HEq.rfl
    xart := HEq.rfl
    xth := HEq.rfl
    xdelta := HEq.rfl
    xB := HEq.rfl
    xacgB := HEq.rfl
    xmodB := HEq.rfl
    xTheta := HEq.rfl
    xhk := HEq.rfl
    xThetaPsi := HEq.rfl
    xtopO := HEq.rfl
    xfinLam := HEq.rfl
    xjL := HEq.rfl
    xs2 := HEq.rfl
    xlamG := HEq.rfl
    xXv := HEq.rfl
    xqs := HEq.rfl
    xres := HEq.rfl
    yFm := HEq.rfl
    yacgFm := HEq.rfl
    ymodFmK := HEq.rfl
    ymodFmO := HEq.rfl
    yactG := HEq.rfl
    yU := HEq.rfl
    ypsiU := HEq.rfl
    yeAlg := HEq.rfl
    yDat := HEq.rfl
    yth := HEq.rfl
    ylev := HEq.rfl
    ythPsi := HEq.rfl
    yMtV := HEq.rfl
    yacgMt := HEq.rfl
    ymodMtK := HEq.rfl
    ymodMtO := HEq.rfl
    yMtLat := HEq.rfl
    ythP := HEq.rfl
    yhkF := HEq.rfl
    yBsup := HEq.rfl
    yembB := HEq.rfl
    ythU := HEq.rfl
    ydelU := HEq.rfl
    ytwPsi := HEq.rfl
    ytwDel := HEq.rfl
    yeH := HEq.rfl
    emb0 := fun _ _ h _ => by cases h; rfl
    emb0b := fun _ _ h _ => by cases h; rfl
    eLL0 := fun _ _ h => by cases h; exact e.apply_symm_apply _
    grp := rfl
    int := fun _ _ h _ => by cases h; rfl }
end GlobalTheory.HeightCounting.Up.CopyEx
