-- Prove2me | solution 2 for GlobalTheory.OneMapRef.SplitProj.om_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:39:45.497805+00:00
-- url     : https://prove2.me/submissions/f72bf56b-d722-4424-ae7b-22329c17a121

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateModelSameThetaFunctionsStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumSplitPlaceReadsThetaClassically
import Definitions.hex_6f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSplitSupportProjectsVacuum
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticCharacterRealFinitePointsMatch
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUnique
import Definitions.hex_bc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelTestFunctionMapLinearInjectiveEquivar
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Definitions.hex_bb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsLatticeVacuumIffSignedRationalFixed
import Definitions.hex_f9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatticeVacuaTensorCorrespondLine
import Definitions.hex_14.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatOEqHatA
import Definitions.hex_7d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransport
import Definitions.hex_c5.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFinitePointMovesVacuumToProjection
import Theorems.hex_d1.hex_d6.Thm_GlobalTheory_OneMapRef_SplitProj_span_of_vset
import Theorems.hex_6e.hex_c7.Thm_GlobalTheory_OneMapRef_SplitProj_fmtC_mul
import Theorems.hex_f2.hex_90.Thm_GlobalTheory_OneMapRef_SplitProj_fmtC_one
import Theorems.hex_c7.hex_ff.Thm_GlobalTheory_OneMapRef_SplitProj_good
import Theorems.hex_a6.hex_8a.Thm_GlobalTheory_OneMapRef_SplitProj_step
import Theorems.hex_ca.hex_aa.Thm_GlobalTheory_OneMapRef_SplitProj_mov_split
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_0e.hex_51.Thm_GlobalTheory_AdTh_SplitClass_alg_parts
import Theorems.hex_4f.hex_87.Thm_GlobalTheory_AdTh_SplitClass_exists_detAt
import Theorems.hex_03.hex_74.Thm_GlobalTheory_AdTh_SplitClass_exists_part
import Theorems.hex_ae.hex_3c.Thm_GlobalTheory_AdTh_SplitClass_mt_inj
import Theorems.hex_4a.hex_6a.Thm_GlobalTheory_AdTh_SplitClass_projA_smul
import Theorems.hex_ec.hex_ce.Thm_GlobalTheory_AdTh_SplitClass_projA_vac
import Theorems.hex_58.hex_63.Thm_GlobalTheory_AdTh_SplitClass_proj_step
import Theorems.hex_35.hex_e9.Thm_GlobalTheory_AdTh_SplitClass_suppAt_iff
import Theorems.hex_84.hex_f9.Thm_GlobalTheory_AdTh_SplitClass_tens_le
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_10.hex_f9.Thm_GlobalTheory_Ker_Grp_mt_inj
import Theorems.hex_cc.hex_26.Thm_GlobalTheory_Ker_Grp_mt_mul
import Theorems.hex_d9.hex_bf.Thm_GlobalTheory_Ker_MovLev_mem_Vset
import Theorems.hex_4f.hex_8b.Thm_GlobalTheory_Ker_isMov_laws
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_13.hex_30.Thm_GlobalTheory_PlaceModelSum_isOrthSum_of_isIdemSum
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_SW_Base_stdL_mem_Vset
import Theorems.hex_51.hex_13.Thm_GlobalTheory_SW_TensLat_tens_le
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_5a.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimA_sympl
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.PeirceDecompositionCut.peirceProjection_apply
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.ThFr.mix_self
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.SplitProj
open GlobalTheory.Ker GlobalTheory.AdTh.SplitClass
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.OneMapRef.SplitProj
theorem _root_.solution (C : Ctx S T) {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (hW : IsWeilDatumO C.ψ S T χS χT om) (hS : S.SigOK) (hT : T.SigOK) {w : D.host.E} (hw : IsIntegral ℤ w)
    (hw1 : w + cc w = 1) (hw2 : IdemTwo w) {B : C.Bas} (hB : C.IsB B) {LT L : Lt D.host.E T.rank}
    (hLT : IsSelfDualC T LT) (hL : SelfD C.X L) (hA : IsAA L LT) {e : AE D} {P : Finset (Pl D.host.E)}
    (he : IsIdemSum e P) {h : GA D S} (hsupp : SuppAt e S h) {y : (AE D)ˣ} (hdet : IsDetAt e S h y)
    {Λ₁ : Lt D.host.E S.rank} (hΛ₁ : Λ₁ ∈ Vset D.host.E S.rank 1) (hm : IsMov (fmtC S h) (stdL D.host.E S.rank) Λ₁)
    {v : TF S.rank C.g} (hv : IsVac C.X C.bas w (tens (stdL D.host.E S.rank) L) v) (κ : ℂ) :
    om (h, 1) (C.Th (C.xB B) (κ • v)) = C.Th (C.xB B)
      ((((χT y : Circle) : ℂ)⁻¹ * (Real.sqrt ((tens (stdL D.host.E S.rank) L).relIndex (tens Λ₁ L) : ℝ) : ℂ)) •
        projA C.X C.bas w (tens Λ₁ L) (κ • v)) := by
  have hSv : stdL D.host.E S.rank ∈ Vset D.host.E S.rank 1 := Base.stdL_mem_Vset S.rank 1
  obtain ⟨-, m1, -, laws⟩ := isMov_laws D _ _ ⟨hSv.1, span_of_vset hSv⟩
  have hinv : ∀ k : GA D S, fmtC S k * fmtC S k⁻¹ = 1 := fun k => by rw [← fmtC_mul, mul_inv_cancel, fmtC_one]
  have hgood := fun Λ => @good D S T C w hw hw1 L hL Λ
  obtain ⟨ι, Q, es, h1, h2, rfl⟩ := PlaceModelSum.isOrthSum_of_isIdemSum he
  have h3 := he.2
  clear he
  induction Q using Finset.induction_on generalizing h y Λ₁ with
  | empty =>
    rw [Finset.sum_empty] at hsupp hdet
    obtain rfl : h = 1 := mt_inj (by
      have := (suppAt_iff _ _ _).1 hsupp
      rw [RingHom.map_zero, add_zero, zero_smul, eq_comm, sub_eq_zero] at this
      exact this)
    obtain rfl : y = 1 := Units.ext (by
      have : (y : AE D) = _ := hdet
      rw [this, zero_mul, zero_add, sub_zero, Units.val_one])
    rw [fmtC_one] at hm
    obtain rfl : Λ₁ = stdL D.host.E S.rank := ((laws 1 1 (one_mul _)).2 _ hSv.1 m1).2.2.1 _ hΛ₁.1 hm
    rw [show ((1, 1) : GA D S × GA D T) = 1 from rfl, map_one, AddSubgroup.relIndex_self, map_one,
      projA_smul C.idx C.sympl C.even (hgood _ hSv) _ hv.1, projA_vac C.idx C.sympl C.even (hgood _ hSv) hv]
    simp
  | insert i Q hi ih =>
    rw [Finset.sum_insert hi] at hsupp hdet h3
    have hsp := h1 i (Finset.mem_insert_self _ _)
    have h1' : ∀ j ∈ Q, IsSplitIdem D (es j) := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have h2' : ∀ j ∈ Q, ∀ k ∈ Q, k ≠ j → es j * es k = 0 := fun j hj k hk =>
      h2 j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have o4 : (∑ j ∈ Q, es j) * (∑ j ∈ Q, es j) = ∑ j ∈ Q, es j :=
      PlaceModelSum.IsOrthSum.idem ⟨ι, Q, es, h1', h2', rfl⟩
    have o7 : es i * ∑ j ∈ Q, es j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => h2 i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        fun hji => hi (hji ▸ hj)
    set a := es i with ha
    set a' := ∑ j ∈ Q, es j with ha'
    have o1 : a * a = a := hsp.1
    have o3 : a * cA D a = 0 := hsp.2.1
    have o2 : cA D a * cA D a = cA D a := by rw [← RingHom.map_mul, o1]
    have o5 : cA D a' * cA D a' = cA D a' := by rw [← RingHom.map_mul, o4]
    have o8 : cA D a * cA D a' = 0 := by rw [← RingHom.map_mul, o7, RingHom.map_zero]
    rw [RingHom.map_add] at h3
    have o9 : a * cA D a' = 0 := by
      linear_combination (a * cA D a') * h3 - (cA D a' * (cA D a + cA D a')) * o1 -
        (cA D a' * (cA D a + cA D a')) * o7 - a * o8 - a * o5
    have o10 : cA D a * a' = 0 := by
      have := congrArg (cA D) o9
      rwa [RingHom.map_mul, cA_cA, RingHom.map_zero] at this
    have o6 : a' * cA D a' = 0 := by linear_combination h3 - o3 - o9 - o10
    have hε : (a + cA D a) * (a + cA D a) = a + cA D a := by linear_combination o1 + o2 + 2 * o3
    have hcε : cA D (a + cA D a) = a + cA D a := by rw [RingHom.map_add, cA_cA, add_comm]
    obtain ⟨h₀, e₀⟩ := exists_part S hε hcε h
    obtain ⟨h', e'⟩ := exists_part S (ε := 1 - (a + cA D a)) (by linear_combination hε)
      (by rw [RingHom.map_sub, RingHom.map_one, hcε]) h
    have hsupp' := (suppAt_iff _ _ _).1 hsupp
    rw [RingHom.map_add] at hsupp'
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := alg_parts o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 hsupp' e₀ e'
    obtain ⟨y₀, hy₀⟩ := exists_detAt S o1 h₀
    obtain ⟨y', hy'⟩ := exists_detAt S o4 h'
    obtain rfl : y = y₀ * y' := Units.ext (by
      rw [Units.val_mul, show (y : AE D) = _ from hdet, show (y₀ : AE D) = _ from hy₀, show (y' : AE D) = _ from hy', b4])
    obtain ⟨⟨Λ', hf', m'⟩, law⟩ := laws _ _ (hinv h')
    have hΛ' : Λ' ∈ Vset D.host.E S.rank 1 := MovLev.mem_Vset C (h := h') (fun p hp => by
      rw [Nat.cast_one, Ideal.span_singleton_one, top_le_iff] at hp
      exact (p.isPrime.ne_top hp).elim) hf'.1 m'
    have hle := tens_le L (mov_split hsp b5 b6 hSv hΛ' hΛ₁ m' hm)
    clear e₀ e' b4 b5 b6 hsupp' hsupp hdet
    obtain rfl : h = h₀ * h' := mt_inj (b1.trans (AdelicLatMove.mt_mul S h₀ h').symm)
    have ih' := ih hΛ' m' h1' h2' ((suppAt_iff _ _ _).2 b3) hy' o6
    have m₀ : IsMov (fmtC S h₀) Λ' Λ₁ := by
      have := (((isMov_laws D _ _ hf').2.2.2 _ _ (hinv h'⁻¹)).2 _ hSv.1 (law _ hf'.1 m').2.1).2.2.2.1 _ _ hm
      rwa [← fmtC_mul, mul_inv_cancel_right] at this
    obtain ⟨b, hb, -⟩ := (hgood _ hΛ').vac C.sympl
    have hc := step C hW hS hT hw hw1 hw2 hB hLT hL hA hΛ' hΛ₁ hsp ((suppAt_iff _ _ _).2 b2) hy₀ m₀ hb
      ((((χT y' : Circle) : ℂ)⁻¹ * (Real.sqrt ((tens (stdL D.host.E S.rank) L).relIndex (tens Λ' L) : ℝ) : ℂ)) *
        SW.ip (κ • v) b)
    rw [mul_smul _ (SW.ip (κ • v) b), ← ((hgood _ hΛ').proj C.idx C.sympl C.even (TensVac.sb_smul κ hv.1) hb).2, ← ih',
      proj_step C.idx C.sympl C.even (hgood _ hSv) (hgood _ hΛ') (hgood _ hΛ₁) hle hv] at hc
    rw [show ((h₀ * h', 1) : GA D S × GA D T) = (h₀, 1) * (h', 1) from Prod.ext rfl (mul_one _).symm, map_mul,
      map_mul, Circle.coe_mul, mul_inv]
    exact hc
end GlobalTheory.OneMapRef.SplitProj
