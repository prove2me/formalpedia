-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitFree.AvgInf.avgInf_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:50.636338+00:00
-- url     : https://prove2.me/submissions/83e809f9-ce24-4c0d-b35e-902fb038b039

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_11.hex_63.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramRightActionIdentities
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_5e.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdeleHaarMapEqScaledVolumeStatement
import Definitions.hex_b5.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexCoordinatesExistAtInfinityStatement
import Definitions.hex_cd.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationAlongContinuousQuotientMapStatement
import Definitions.hex_ac.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowthStatement
import Definitions.hex_00.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDensityFromBoxVolumeGrowthStatement
import Definitions.hex_2e.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodSetCompactLinearlyIndependentStatement
import Definitions.hex_21.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCompactSetDensityBoundedStatement
import Definitions.hex_59.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanMeasureScalingByUnitsStatement
import Definitions.hex_4b.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanHermitianScalingByUnitsStatement
import Definitions.hex_b5.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPreservesArchimedeanHaarStatement
import Definitions.hex_61.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearPushforwardHermitianMeasureStatement
import Definitions.hex_5f.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzArchContinuousIntegrableStatement
import Definitions.hex_9c.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenLE
import Definitions.hex_d7.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanSiegelWeilMeasure
import Theorems.hex_0f.hex_24.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_isSplitK_of_isCoord
import Theorems.hex_4a.hex_44.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_denLE_image
import Theorems.hex_83.hex_c3.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_dom_generic
import Theorems.hex_c8.hex_f2.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_shearK_eq_rmul
import Theorems.hex_34.hex_c6.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_shearK_neg
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_bf.hex_6a.Thm_GlobalTheory_CompanionTheory_SW_GaussOne_subst
import Theorems.hex_eb.hex_72.Thm_GlobalTheory_CompanionTheory_SW_GramAlg_gram_algebra
import Theorems.hex_ca.hex_c1.Thm_GlobalTheory_CompanionTheory_SW_HermTop_herm_top
import Theorems.hex_16.hex_47.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_mixOp_apply
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_98.hex_f1.Thm_GlobalTheory_T_archimedean_compact_set_density_bounded
import Theorems.hex_b0.hex_e2.Thm_GlobalTheory_T_archimedean_hermitian_scaling_by_units
import Theorems.hex_2c.hex_58.Thm_GlobalTheory_T_archimedean_measure_scaling_by_units
import Theorems.hex_a6.hex_4f.Thm_GlobalTheory_T_complex_coordinates_exist_at_infinity
import Theorems.hex_2b.hex_21.Thm_GlobalTheory_T_coordinate_haar_measure
import Theorems.hex_19.hex_4e.Thm_GlobalTheory_T_disintegration_along_continuous_quotient_map
import Theorems.hex_ea.hex_6e.Thm_GlobalTheory_T_good_set_compact_linearly_independent
import Theorems.hex_01.hex_88.Thm_GlobalTheory_T_infinite_adele_haar_map_eq_scaled_volume
import Theorems.hex_0d.hex_5f.Thm_GlobalTheory_T_infinite_adeles_local_ring_totally_real
import Theorems.hex_76.hex_d7.Thm_GlobalTheory_T_schwartz_arch_continuous_integrable
import Theorems.hex_bb.hex_78.Thm_GlobalTheory_T_shear_preserves_archimedean_haar
import Theorems.hex_d6.hex_d1.Thm_GlobalTheory_T_shear_pushforward_hermitian_measure
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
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
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_e3.hex_a3.Thm_PI_VolStabS_HasDens_sub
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
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound.mixOp_apply
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GroundTheory.Global.coe_circleToUnits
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf
namespace GlobalTheory.CompanionTheory.WhitFree.AvgInf
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ n : ℕ, 0 < n → 2 * n < M → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (laminf : Measure (Ainf F)), GlobalTheory.CompanionTheory.SW.IsStdInf laminf → ∀ minf : HermR (Ainf F) σ n → Measure (Fin n → Fin M → Ainf F ⊗[F] E), IsGramFibFree (Ainf F) σ J n (GlobalTheory.CompanionTheory.SW.coordW (Ainf F) b laminf n M) (GlobalTheory.CompanionTheory.SW.coordHerm (Ainf F) σ b laminf n) minf → ∀ (c : HermR (Ainf F) σ n) (φ : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ), GlobalTheory.Published.SiegelOneVector.IsSchwartzArch φ → Measurable φ ∧ Integrable φ (minf c) ∧ ∀ ρ : ℕ → HermR (Ainf F) σ n → ℝ, (∀ k, Continuous (ρ k) ∧ HasCompactSupport (ρ k) ∧ (∀ y, 0 ≤ ρ k y) ∧ 0 < ∫ y, ρ k y ∂(GlobalTheory.CompanionTheory.SW.coordHerm (Ainf F) σ b laminf n)) → Filter.Tendsto (fun k => tsupport (ρ k)) Filter.atTop (nhds (0 : HermR (Ainf F) σ n)).smallSets → (∀ k, Integrable (fun X => φ X * (gramTest (Ainf F) σ J c (ρ k) X : ℂ)) (GlobalTheory.CompanionTheory.SW.coordW (Ainf F) b laminf n M)) ∧ Filter.Tendsto (fun k => (∫ X, φ X * (gramTest (Ainf F) σ J c (ρ k) X : ℂ) ∂(GlobalTheory.CompanionTheory.SW.coordW (Ainf F) b laminf n M)) / ((∫ y, ρ k y ∂(GlobalTheory.CompanionTheory.SW.coordHerm (Ainf F) σ b laminf n) : ℝ) : ℂ)) Filter.atTop (nhds (∫ X, φ X ∂(minf c))) := by
  intro F E _ _ _ _ _ σ hCM M J hJ n hn hM d b lam hinf minf hminf c φ hφ
  classical
  have hlam : lam.IsAddHaarMeasure := hinf.1
  obtain ⟨ρ0, e, hρ0, he, hρe, -⟩ := GlobalTheory.T.infinite_adele_haar_map_eq_scaled_volume F hCM.1
  obtain ⟨τ₀, κ, hco⟩ := GlobalTheory.T.complex_coordinates_exist_at_infinity F E σ hCM ρ0 e hρ0 he hρe
  obtain ⟨hκ, -, hκa⟩ := isSplitK_of_isCoord hCM hco
  have hloc := GlobalTheory.T.infinite_adeles_local_ring_totally_real F hCM.1
  obtain ⟨hTR, hLC, hSC, hT2, -⟩ := id hloc
  haveI := hTR
  haveI := hLC
  haveI := hSC
  haveI := hT2
  haveI : BorelSpace (Ainf F) := ⟨rfl⟩
  obtain ⟨hTK, hLK, hSK, hTK2, -, -, -, hBor, -, -⟩ := GlobalTheory.T.tensor_locally_compact_ring F E σ hCM (Ainf F)
  haveI := hTK
  haveI := hLK
  haveI := hSK
  haveI := hTK2
  haveI := hBor n M
  obtain ⟨hLH, hSH, hT2H, hBH, hG⟩ := GlobalTheory.CompanionTheory.SW.HermTop.herm_top F E σ hCM (Ainf F) n
  haveI := hLH
  haveI := hSH
  haveI := hT2H
  haveI := hBH
  haveI i1 : LocallyCompactSpace (HeckeCharacterZeroLocus.SiegelWeilU.HermR (Ainf F) σ n) := hLH
  haveI i2 : SecondCountableTopology (HeckeCharacterZeroLocus.SiegelWeilU.HermR (Ainf F) σ n) := hSH
  haveI i3 : T2Space (HeckeCharacterZeroLocus.SiegelWeilU.HermR (Ainf F) σ n) := hT2H
  haveI i4 : BorelSpace (HeckeCharacterZeroLocus.SiegelWeilU.HermR (Ainf F) σ n) := ⟨rfl⟩
  haveI i5 : LocallyCompactSpace (HermR (Ainf F) σ n) := hLH
  haveI i6 : SecondCountableTopology (HermR (Ainf F) σ n) := hSH
  haveI i7 : T2Space (HermR (Ainf F) σ n) := hT2H
  haveI i8 : BorelSpace (HermR (Ainf F) σ n) := ⟨rfl⟩
  obtain ⟨-, hW, hH⟩ := GlobalTheory.T.coordinate_haar_measure F E σ hCM (Ainf F) d b lam hlam
  haveI := hW n M
  haveI := hH n
  obtain ⟨halg, -, -, hmem, -⟩ := GlobalTheory.CompanionTheory.SW.GramAlg.gram_algebra F E σ hCM M J hJ (Ainf F) n
  set μ := GlobalTheory.CompanionTheory.SW.coordW (Ainf F) b lam n M with hμdef
  set ν := GlobalTheory.CompanionTheory.SW.coordHerm (Ainf F) σ b lam n with hνdef
  set Q := GlobalTheory.CompanionTheory.SiegelND.Coef.gramH hCM hJ (Ainf F) (n := n) with hQdef
  have hQc : Continuous Q := by
    obtain ⟨G, hGc, hGe⟩ := hG M J hJ
    have : Q = G := by
      funext X
      exact Subtype.ext (hGe X)
    rw [this]
    exact hGc
  have hQv : ∀ X, (Q X : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) = gramR (Ainf F) σ J X := fun _ => rfl
  obtain ⟨hbc, hUo, hgood⟩ := GlobalTheory.T.good_set_compact_linearly_independent (Ainf F ⊗[F] E) (NumberField.InfinitePlace F) κ hκ n M
  have hd : d = 2 := by
    rw [← hCM.2.2.1, Module.finrank_eq_card_basis b, Fintype.card_fin]
  subst hd
  obtain ⟨C₀, hC₀, hden⟩ := GlobalTheory.T.archimedean_compact_set_density_bounded F E σ hCM M J hJ n hn hM 2 b lam hlam (boxK κ fun _ _ => 1) (hbc _)
  have hcj : ∀ h : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E), Continuous fun S : HermR (Ainf F) σ n =>
      HeckeCharacterZeroLocus.SiegelWeilU.cT (sigR (Ainf F) σ) h * (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) * h := fun h =>
    (continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const
  let τg : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E) → HermR (Ainf F) σ n → HermR (Ainf F) σ n := fun g S =>
    ⟨HeckeCharacterZeroLocus.SiegelWeilU.cT (sigR (Ainf F) σ) g * (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) * g, hmem S g⟩
  have hτm : ∀ g, Measurable (τg g) := fun g => ((hcj g).subtype_mk _).measurable
  have hτq : ∀ g X, Q (GlobalTheory.CompanionTheory.SW.rmul (Ainf F) X g) = τg g (Q X) := fun g X => Subtype.ext (halg X g)
  have hrc : ∀ h : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E),
      Continuous fun X : Fin n → Fin M → Ainf F ⊗[F] E => GlobalTheory.CompanionTheory.SW.rmul (Ainf F) X h := by
    intro h
    refine continuous_pi fun b => continuous_pi fun i => ?_
    simp only [GlobalTheory.CompanionTheory.SW.rmul]
    refine continuous_finset_sum _ fun k _ => ?_
    have h1 : Continuous fun Y : Fin n → Fin M → Ainf F ⊗[F] E => Y k i :=
      (continuous_apply i).comp (continuous_apply k)
    exact h1.mul continuous_const
  have hsh : ∀ (S : Set (Fin n → Fin M → Ainf F ⊗[F] E)) (C : ℝ≥0∞) (a : Fin n) (s : Fin n → Ainf F ⊗[F] E), s a = 0 →
      DenLE μ ν Q S C → DenLE μ ν Q (shearK a s '' S) C := by
    intro S C a s hs hS
    have hsn : (-s) a = 0 := by simp [hs]
    have hcs : ∀ s' : Fin n → Ainf F ⊗[F] E,
        Continuous (shearK a s' : (Fin n → Fin M → Ainf F ⊗[F] E) → _) := by
      intro s'
      have : (shearK a s' : (Fin n → Fin M → Ainf F ⊗[F] E) → _) =
          fun X => GlobalTheory.CompanionTheory.SW.rmul (Ainf F) X (shearM a s') := funext fun X => shearK_eq_rmul _ a s' X
      rw [this]
      exact hrc _
    let eT : (Fin n → Fin M → Ainf F ⊗[F] E) ≃ₜ (Fin n → Fin M → Ainf F ⊗[F] E) :=
      { toFun := shearK a s
        invFun := shearK a (-s)
        left_inv := fun X => shearK_neg a s hs X
        right_inv := fun X => by
          have := shearK_neg a (-s) hsn X
          rwa [neg_neg] at this
        continuous_toFun := hcs s
        continuous_invFun := hcs (-s) }
    have hT : MeasurableEmbedding (shearK a s : (Fin n → Fin M → Ainf F ⊗[F] E) → _) := eT.measurableEmbedding
    have hμ' : μ.map (shearK a s) = (1 : ℝ≥0) • μ := by
      rw [one_smul]
      exact GlobalTheory.T.shear_preserves_archimedean_haar F E σ hCM n M 2 b lam hlam a s hs
    have hν' : ν.map (τg (shearM a s)) = (1 : ℝ≥0) • ν := by
      rw [one_smul]
      exact GlobalTheory.T.shear_pushforward_hermitian_measure F E σ hCM n 2 b lam hlam a s hs _ (hτm _) fun S => rfl
    have := denLE_image hT (hτm (shearM a s)) (fun X => by rw [shearK_eq_rmul]; exact hτq _ X) one_ne_zero hμ' hν' hS
    have e1 : (((1 : ℝ≥0)⁻¹ * 1 : ℝ≥0) : ℝ≥0∞) * C = C := by simp
    rw [e1] at this
    exact this
  have hbox : ∀ r : Fin n → NumberField.InfinitePlace F → ℝ, (∀ a w, 0 < r a w) →
      DenLE μ ν Q (boxK κ r) (C₀ * ∏ a, ∏ w, ENNReal.ofReal (r a w) ^ (2 * (M - n))) := by
    intro r hr
    let t : Fin n → Ainf F := fun a => e.symm (r a)
    let ti : Fin n → Ainf F := fun a => e.symm (fun w => (r a w)⁻¹)
    have het : ∀ a, e (t a) = r a := fun a => e.apply_symm_apply _
    have htt : ∀ a, t a * ti a = 1 := by
      intro a
      apply e.injective
      rw [map_mul, map_one, het]
      funext w
      simp only [ti, e.apply_symm_apply, Pi.mul_apply, Pi.one_apply]
      exact mul_inv_cancel₀ (hr a w).ne'
    have ht : ∀ a, IsUnit (t a) := fun a => IsUnit.of_mul_eq_one _ (htt a)
    let al : Ainf F → Ainf F ⊗[F] E := algebraMap (Ainf F) (Ainf F ⊗[F] E)
    have hal1 : ∀ a, al (t a) * al (ti a) = 1 := fun a => by
      simp only [al]
      rw [← map_mul, htt, map_one]
    let g : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E) := Matrix.diagonal fun a => al (t a)
    let T : (Fin n → Fin M → Ainf F ⊗[F] E) → (Fin n → Fin M → Ainf F ⊗[F] E) := fun X a i => al (t a) * X a i
    have hTr : ∀ X, T X = GlobalTheory.CompanionTheory.SW.rmul (Ainf F) X g := by
      intro X
      funext a i
      simp [T, g, GlobalTheory.CompanionTheory.SW.rmul, Matrix.diagonal_apply, mul_comm]
    have hTc : ∀ u : Fin n → Ainf F ⊗[F] E, Continuous fun (X : Fin n → Fin M → Ainf F ⊗[F] E) a i => u a * X a i := by
      intro u
      refine continuous_pi fun a => continuous_pi fun i => ?_
      exact continuous_const.mul ((continuous_apply i).comp (continuous_apply a))
    let eT : (Fin n → Fin M → Ainf F ⊗[F] E) ≃ₜ (Fin n → Fin M → Ainf F ⊗[F] E) :=
      { toFun := T
        invFun := fun X a i => al (ti a) * X a i
        left_inv := fun X => by
          funext a i
          simp only [T]
          rw [← mul_assoc, mul_comm (al (ti a)), hal1, one_mul]
        right_inv := fun X => by
          funext a i
          simp only [T]
          rw [← mul_assoc, hal1, one_mul]
        continuous_toFun := hTc _
        continuous_invFun := hTc _ }
    have hT : MeasurableEmbedding T := eT.measurableEmbedding
    have hsal : ∀ x : Ainf F, sigR (Ainf F) σ (al x) = al x := by
      intro x
      simp [al, sigR, Algebra.TensorProduct.algebraMap_apply]
    have hτe : ∀ (S : HeckeCharacterZeroLocus.SiegelWeilU.HermR (Ainf F) σ n) i j,
        (τg g S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) i j =
          al (t i) * (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) i j * al (t j) := by
      intro S i j
      have h1 : HeckeCharacterZeroLocus.SiegelWeilU.cT (sigR (Ainf F) σ) g = g := by
        ext p q
        by_cases hpq : p = q
        · subst hpq
          simp [HeckeCharacterZeroLocus.SiegelWeilU.cT, g, hsal]
        · have hqp : q ≠ p := fun h => hpq h.symm
          simp [HeckeCharacterZeroLocus.SiegelWeilU.cT, g, Matrix.diagonal_apply, hpq, hqp]
      show (HeckeCharacterZeroLocus.SiegelWeilU.cT (sigR (Ainf F) σ) g * (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) * g) i j = _
      rw [h1]
      simp only [g, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hμ' := GlobalTheory.T.archimedean_measure_scaling_by_units F E σ hCM n M 2 b lam hlam e he t ht
    have hν' := GlobalTheory.T.archimedean_hermitian_scaling_by_units F E σ hCM n 2 b lam hlam e he t ht (τg g) (hτm g) hτe
    set P : Fin n → ℝ≥0 := fun a => ∏ w, ‖e (t a) w‖₊ with hP
    have hP0 : ∀ a, P a ≠ 0 := by
      intro a
      refine Finset.prod_ne_zero_iff.2 fun w _ => ?_
      rw [het]
      exact nnnorm_ne_zero_iff.2 (hr a w).ne'
    have ha : (∏ a, ((P a)⁻¹) ^ (2 * M)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (inv_ne_zero (hP0 a))
    have hq : ∀ X, Q (T X) = τg g (Q X) := fun X => by rw [hTr]; exact hτq g X
    have h1 := denLE_image hT (hτm g) hq ha hμ' hν' hden
    have himg : T '' (boxK κ fun _ _ => 1) = boxK κ r := by
      have hκn : ∀ (a : Fin n) (x : Ainf F ⊗[F] E) w, ‖κ (al (t a) * x) w‖ = r a w * ‖κ x w‖ := by
        intro a x w
        rw [map_mul, Pi.mul_apply, norm_mul, show κ (al (t a)) w = (e (t a) w : ℂ) from hκa _ _, het,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr a w)]
      ext X
      constructor
      · rintro ⟨Z, hZ, rfl⟩ a i w
        show ‖κ (al (t a) * Z a i) w‖ ≤ r a w
        rw [hκn]
        have := hZ a i w
        nlinarith [hr a w, norm_nonneg (κ (Z a i) w)]
      · intro hX
        refine ⟨eT.symm X, ?_, eT.apply_symm_apply X⟩
        intro a i w
        have h2 : T (eT.symm X) = X := eT.apply_symm_apply X
        have h3 := hX a i w
        rw [← h2] at h3
        change ‖κ (al (t a) * (eT.symm X) a i) w‖ ≤ r a w at h3
        rw [hκn] at h3
        have := hr a w
        by_contra hc
        push_neg at hc
        nlinarith
    rw [himg] at h1
    have hconst : (((∏ a, ((P a)⁻¹) ^ (2 * M))⁻¹ * ∏ a, ((P a)⁻¹) ^ (2 * n) : ℝ≥0) : ℝ≥0∞) * C₀ =
        C₀ * ∏ a, ∏ w, ENNReal.ofReal (r a w) ^ (2 * (M - n)) := by
      have hk : ∀ a, ((P a)⁻¹ ^ (2 * M))⁻¹ * (P a)⁻¹ ^ (2 * n) = P a ^ (2 * (M - n)) := by
        intro a
        obtain ⟨k, rfl⟩ : ∃ k, M = n + k := ⟨M - n, by omega⟩
        have hx := hP0 a
        rw [Nat.add_sub_cancel_left, mul_add, inv_pow, inv_inv, pow_add, inv_pow, mul_comm,
          inv_mul_cancel_left₀ (pow_ne_zero _ hx)]
      have h2 : ((∏ a, ((P a)⁻¹) ^ (2 * M))⁻¹ * ∏ a, ((P a)⁻¹) ^ (2 * n) : ℝ≥0) = ∏ a, P a ^ (2 * (M - n)) := by
        rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ => hk a
      rw [h2, mul_comm]
      congr 1
      push_cast
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [hP]
      push_cast
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [het]
      congr 1
      rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (hr a w).le]
      congr 1
      ext
      simp [abs_of_pos (hr a w)]
    rw [hconst] at h1
    exact h1
  have hbm : ∀ r : Fin n → NumberField.InfinitePlace F → ℝ, MeasurableSet (boxK (M := M) κ r) :=
    fun r => (hbc r).measurableSet
  obtain ⟨hφc, hφi, ⟨B, hB⟩, hdec⟩ := GlobalTheory.T.schwartz_arch_continuous_integrable F E σ hCM κ hκ n M 2 b lam hlam φ hφ
  have hdom : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ A : Set (Fin n → Fin M → Ainf F ⊗[F] E), IsCompact A ∧
      A ⊆ {X | LinearIndependent (Ainf F ⊗[F] E) X} ∧ ∀ Y, MeasurableSet Y →
        ∫⁻ X in Aᶜ ∩ Q ⁻¹' Y, ‖φ X‖ₑ ∂μ ≤ ε * ν Y := by
    intro ε hε
    obtain ⟨R, ε', h0, h⟩ := dom_generic κ hn hM hC₀ hbox hsh hQc.measurable hbm hB hdec hε
    exact ⟨goodK κ R ε', (hgood R ε' h0).1, (hgood R ε' h0).2, h⟩
  let Q' : (Fin n → Fin M → Ainf F ⊗[F] E) → HeckeCharacterZeroLocus.SiegelWeilU.HermR (Ainf F) σ n := Q
  have hQc' : Continuous Q' := hQc
  have key := GlobalTheory.T.disintegration_along_continuous_quotient_map (Fin n → Fin M → Ainf F ⊗[F] E) (HeckeCharacterZeroLocus.SiegelWeilU.HermR (Ainf F) σ n)
    (Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) μ ν (gramR (Ainf F) σ J) Subtype.val Q' _ minf hUo hQc'
    Subtype.val_injective hQv hminf φ hφc hφi hdom c
  refine ⟨hφc.measurable, key.1, fun ρ hρ hs => ?_⟩
  have hgt : ∀ k X, gramTest (Ainf F) σ J c (ρ k) X = ρ k (c - Q X) := by
    intro k X
    have hm : (c : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) - gramR (Ainf F) σ J X ∈ HermR (Ainf F) σ n := (c - Q X).2
    unfold gramTest
    exact dif_pos hm
  let r : ℕ → HermR (Ainf F) σ n → ℝ := fun k y => ρ k (c - y)
  have hr1 : ∀ k, Continuous (r k) := fun k => (hρ k).1.comp (continuous_const.sub continuous_id)
  have hr2 : ∀ k, HasCompactSupport (r k) := fun k => (hρ k).2.1.comp_homeomorph (Homeomorph.subLeft c)
  have hint : ∀ k, ∫ y, r k y ∂ν = ∫ y, ρ k y ∂ν := fun k => integral_sub_left_eq_self (G := HeckeCharacterZeroLocus.SiegelWeilU.HermR (Ainf F) σ n) (ρ k) ν c
  have hrk : ∀ k, Continuous (r k) ∧ HasCompactSupport (r k) ∧ (∀ y, 0 ≤ r k y) ∧ 0 < ∫ y, r k y ∂ν :=
    fun k => ⟨hr1 k, hr2 k, fun y => (hρ k).2.2.1 _, by rw [hint]; exact (hρ k).2.2.2⟩
  have hrs : Filter.Tendsto (fun k => tsupport (r k)) Filter.atTop (nhds c).smallSets := by
    rw [Filter.tendsto_smallSets_iff]
    intro t ht
    have h0 : (fun u => c - u) ⁻¹' t ∈ nhds (0 : HermR (Ainf F) σ n) := by
      have : Continuous fun u : HermR (Ainf F) σ n => c - u := continuous_const.sub continuous_id
      exact this.continuousAt.preimage_mem_nhds (by simpa using ht)
    filter_upwards [(Filter.tendsto_smallSets_iff.1 hs) _ h0] with k hk y hy
    have h1 : tsupport (r k) = (Homeomorph.subLeft c) ⁻¹' tsupport (ρ k) :=
      tsupport_comp_eq_preimage (ρ k) (Homeomorph.subLeft c)
    rw [h1] at hy
    have := hk hy
    simpa using this
  have hlim := key.2 r hrk hrs
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := (hr2 k).exists_bound_of_continuous (hr1 k)
    refine (hφi.norm.mul_const C).mono' ?_ (Filter.Eventually.of_forall fun X => ?_)
    · refine hφc.aestronglyMeasurable.mul ?_
      have : (fun X => ((gramTest (Ainf F) σ J c (ρ k) X : ℝ) : ℂ)) = fun X => ((r k (Q X) : ℝ) : ℂ) := by
        funext X
        rw [hgt]
      rw [this]
      exact (Complex.continuous_ofReal.comp ((hr1 k).comp hQc)).aestronglyMeasurable
    · rw [norm_mul, hgt, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · refine (hlim.congr fun k => ?_)
    rw [hint]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    show φ X * ((r k (Q X) : ℝ) : ℂ) = φ X * ((gramTest (Ainf F) σ J c (ρ k) X : ℝ) : ℂ)
    rw [hgt]
end GlobalTheory.CompanionTheory.WhitFree.AvgInf
