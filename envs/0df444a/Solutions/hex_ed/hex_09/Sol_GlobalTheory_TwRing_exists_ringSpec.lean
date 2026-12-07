-- Prove2me | solution 1 for GlobalTheory.TwRing.exists_ringSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:16:40.343321+00:00
-- url     : https://prove2.me/submissions/342a1c1e-198c-4658-b097-e8ce5073716d

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_3b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmConjugationOmega
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteResidueField
import Definitions.hex_65.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCyclotomicUnramifiedCompletedIntegersStatement
import Definitions.hex_69.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPadicAlgClPadicComplexEqComplexStatement
import Definitions.hex_43.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingEquivAlgClosedOverNumberFieldCompEqStatement
import Definitions.hex_3d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFiniteExtPadicRingOfIntegersIffNormLeOneStatement
import Definitions.hex_d3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaximalIdealIffNormLtOneStatement
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingEquivFinExtIntegersPadicIntOfStatement
import Definitions.hex_ff.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersToCompletedUnramifiedCompositumStatement
import Definitions.hex_eb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitePrimitiveRootStatement
import Definitions.hex_59.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedHeckeCharIdeleValueUniformiserStatement
import Definitions.hex_26.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaTildeIsUnitArgAtCmTypePlacesStatement
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockValAeStatement
import Definitions.hex_6f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefficientFieldLowerBoundsStatement
import Definitions.hex_de.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistRingsCharactersClassGroups
import Theorems.hex_0d.hex_b9.Thm_GlobalTheory_TwRing_exists_prime_mem
import Theorems.hex_9f.hex_4e.Thm_GlobalTheory_TwRing_exists_ringEquiv_over
import Theorems.hex_1c.hex_80.Thm_GlobalTheory_TwRing_card_padicAlgCl
import Theorems.hex_17.hex_dd.Thm_GlobalTheory_TwRing_card_padicComplex
import Theorems.hex_2d.hex_1e.Thm_GlobalTheory_TwRing_mem_OL_iff
import Theorems.hex_de.hex_1a.Thm_GlobalTheory_TwRing_mem_maximalIdeal_OL_iff
import Theorems.hex_b1.hex_91.Thm_GlobalTheory_TwRing_exists_equiv_intOf
import Theorems.hex_5e.hex_de.Thm_GlobalTheory_TwRing_exists_toClC
import Theorems.hex_ef.hex_86.Thm_GlobalTheory_TwRing_ok_laws
import Theorems.hex_df.hex_e5.Thm_GlobalTheory_TwRing_hc_at
import Theorems.hex_e7.hex_5b.Thm_GlobalTheory_TwRing_placesOver_inj
import Theorems.hex_c7.hex_cb.Thm_GlobalTheory_TwRing_eta_unitArg
import Theorems.hex_4d.hex_e8.Thm_GlobalTheory_TwRing_vals_block
import Theorems.hex_6e.hex_a6.Thm_GlobalTheory_TwRing_vals_zero
import Theorems.hex_49.hex_66.Thm_GlobalTheory_TwRing_frob_read
import Theorems.hex_4d.hex_0a.Thm_GlobalTheory_TwRing_read_of_isGal
import Theorems.hex_3e.hex_90.Thm_GlobalTheory_TwRing_exists_padicBaseField_integral_places
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_f3.hex_58.Thm_Formalism_HC_D7_exists_prime_mem
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_83.Thm_Formalism_L2_NC_HC_At_mul
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_95.hex_39.Thm_Formalism_L2_TwC_coe_pDC
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a2.hex_20.Thm_GlobalTheory_CoefInt_integers_laws
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_CycClosure_clC_mono
import Theorems.hex_ff.hex_b5.Thm_GlobalTheory_EmbThroughCompletion_mem_OL_iff
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_GalChar_AlmostIn_mul
import Theorems.hex_17.hex_15.Thm_GlobalTheory_GalChar_almostIn_of_valuesIn
import Theorems.hex_8a.hex_34.Thm_GlobalTheory_GalChar_conj_conj
import Theorems.hex_9c.hex_16.Thm_GlobalTheory_GalChar_galois_characters_of_artin
import Theorems.hex_22.hex_d9.Thm_GlobalTheory_GalChar_odd_r
import Theorems.hex_9c.hex_ee.Thm_GlobalTheory_GalChar_sideIso_false
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_cd.hex_31.Thm_GlobalTheory_HeightCounting_ToClC_exists_toClC
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_16.hex_23.Thm_GlobalTheory_MemN_exists_isCMConjOm_nData
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_39.hex_35.Thm_GlobalTheory_ResidueRoot_norm_p_lt_one
import Theorems.hex_03.hex_38.Thm_GlobalTheory_RingCls_art_anti
import Theorems.hex_d6.hex_fc.Thm_GlobalTheory_RingCls_exists_ringClass_host
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_de.hex_de.Thm_GlobalTheory_T_exists_cyclotomic_unramified_completed_integers
import Theorems.hex_d7.hex_2e.Thm_GlobalTheory_TameLabels_odd_r
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_31.hex_e5.Thm_P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
import Theorems.hex_f5.hex_82.Thm_P2M_Formalism_L2_NC_HC_mul___082d14869b16
import Theorems.hex_c9.hex_1f.Thm_P2M_Formalism_L2_NC_HC_one___541991261b81
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
attribute [local simp] P2M_Formalism_L2_NC_HC_mul___082d14869b16
attribute [local simp] P2M_Formalism_L2_NC_HC_one___541991261b81
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TwRing
open GlobalTheory.GalChar Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.HeckeGal
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.TwRing
theorem _root_.solution (hA : GlobalTheory.Published.GlobalArtinReciprocity) : ∀ (D : D7) (cf : CharFrame D) (J : ∀ (l : ℕ) [Fact l.Prime] (w : HeightOneSpectrum (𝓞 ↥D.LL0)), ((l : ℕ) : 𝓞 ↥D.LL0) ∈ w.asIdeal → (↥D.LL0 →+* PadicAlgCl l)), (∀ (l : ℕ) [Fact l.Prime] w h (x : 𝓞 ↥D.LL0), x ∈ w.asIdeal ↔ ‖J l w h x‖ < 1) → ValLL0 D cf → (∀ x : D.LL0, star (x : D.what₂.LL) ∈ D.LL0) → (∀ j g, ∃ z : ℤ, eExp D j g = z) → ∃ c0 : Big D, ∀ (b0 b1 : Big D) (Sx : Finset (PlE D.host)), (∀ (l : ℕ) [Fact l.Prime] j, (c0 l j).1 ≤ (b0 l j).1) → ∃ (T : TwR D.LL0 D.nd) (Sp : RingSpec D cf b0 b1 Sx T), ∀ i, Sp.j0 i = J (T.l i) (Sp.eTw i) (Sp.pl_emb i).1 ∧ Sp.K0 i = b0 (T.l i) (Sp.j0 i) ∧ Sp.Lw i = b1 (T.l i) (Sp.j0 i) := by
  intro D cf J hJ hV hstar hE
  obtain ⟨c0, hc0⟩ := exists_padicBaseField_integral_places D
  refine ⟨c0, fun b0 b1 Sx hb => ?_⟩
  choose lw hlw using fun w : HeightOneSpectrum (𝓞 ↥D.LL0) => exists_prime_mem ↥D.LL0 w
  haveI hF : ∀ w, Fact (lw w).Prime := fun w => ⟨(hlw w).1⟩
  set j0 : ∀ w, ↥D.LL0 →+* PadicAlgCl (lw w) := fun w => J (lw w) w (hlw w).2 with hj0
  set K0 : ∀ w, Loc.FinExt (lw w) := fun w => b0 (lw w) (j0 w) with hK0
  set Lw : ∀ w, Loc.FinExt (lw w) := fun w => b1 (lw w) (j0 w) with hLw
  have hco := fun w => GlobalTheory.CoefInt.integers_laws (lw w) (K0 w)
  haveI hdvr0 : ∀ w, IsDiscreteValuationRing ↥(Loc.OL (K0 w)) := fun w => (hco w).fst
  haveI hfin0 : ∀ w, Module.Finite ℤ_[lw w] ↥(Loc.OL (K0 w)) := fun w => (hco w).snd.1
  haveI hfr0 : ∀ w, IsFractionRing ↥(Loc.OL (K0 w)) ↥(K0 w).1 := fun w => (hco w).snd.2.2.2.2
  have hclc := fun w k => GlobalTheory.T.exists_cyclotomic_unramified_completed_integers (lw w) (K0 w) (Lw w) k
  have hmu0 : ∀ w, muK (lw w) 0 = ⊥ := fun w => (hclc w 0).snd.2.2.2.2.1
  have hkt : ∀ w, Kt (lw w) (K0 w) (Lw w) ⊔ muK (lw w) 0 = Kt (lw w) (K0 w) (Lw w) := fun w => by
    rw [hmu0 w, sup_bot_eq]
  have hclc0 := fun w => hkt w ▸ hclc w 0
  haveI hdvrO : ∀ w, IsDiscreteValuationRing ↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w))) := fun w => (hclc0 w).fst
  haveI hdvrOk : ∀ w k, IsDiscreteValuationRing ↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w) ⊔ muK (lw w) k)) :=
    fun w k => (hclc w k).fst
  choose toO htoO using fun w => exists_toClC (lw w) (K0 w) (Lw w)
  choose cc hcc using GlobalTheory.MemN.exists_isCMConjOm_nData D.R D.host D.what₂ D.nd

  obtain ⟨art, ha⟩ := hA D.host.E D.nd.Om
  let C : GlobalTheory.Mem.Chr.HFrame D.host (fun j => eExp D j) :=
    ⟨cf.P, cf.W, cf.mu0, cf.eta, cf.chiPsi, cf.del, cf.del', cf.isMu0, cf.isEta, cf.isChi, cf.isDel, cf.isDel'⟩
  have hGal := galois_characters_of_artin D.R D.host D.nd.Om cc hcc (fun j => eExp D j) hE C D.nd.g_split art ha
  have hTw := hGal.1

  let φ : ∀ w, FractionRing ↥(Loc.OL (K0 w)) ≃ₐ[↥(Loc.OL (K0 w))] ↥(K0 w).1 := fun w =>
    IsLocalization.algEquiv (nonZeroDivisors ↥(Loc.OL (K0 w))) (FractionRing ↥(Loc.OL (K0 w))) ↥(K0 w).1
  have hj0K : ∀ w x, j0 w x ∈ (K0 w).1 := fun w x => hb (lw w) (j0 w) ((hc0 (lw w) (j0 w)).1 x)
  let jK : ∀ w, ↥D.LL0 →+* ↥(K0 w).1 := fun w => (j0 w).codRestrict (K0 w).1 (hj0K w)
  let κ : ∀ w, FractionRing ↥(Loc.OL (K0 w)) →+* PadicAlgCl (lw w) := fun w =>
    ((K0 w).1.val.toRingHom).comp (φ w).toRingEquiv.toRingHom
  let emb0 : ∀ w, ↥D.LL0 →+* FractionRing ↥(Loc.OL (K0 w)) := fun w => (φ w).symm.toRingEquiv.toRingHom.comp (jK w)
  let st : ↥D.LL0 → ↥D.LL0 := fun x => ⟨star (x : D.what₂.LL), hstar x⟩
  let stH : ↥D.LL0 →+* ↥D.LL0 :=
    { toFun := st
      map_one' := Subtype.ext (by simp [st])
      map_mul' := fun x y => Subtype.ext (by simp [st, star_mul'])
      map_zero' := Subtype.ext (by simp [st])
      map_add' := fun x y => Subtype.ext (by simp [st]) }
  let emb0b : ∀ w, ↥D.LL0 →+* FractionRing ↥(Loc.OL (K0 w)) := fun w => (emb0 w).comp stH
  have hκemb : ∀ w x, κ w (emb0 w x) = j0 w x := fun w x => by
    simp [κ, emb0, jK]
  have hcard : ∀ w, Cardinal.aleph0 < Cardinal.mk (PadicAlgCl (lw w)) := fun w => by
    rw [card_padicAlgCl, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  choose ι hι using fun w => exists_ringEquiv_over ↥D.LL0 (PadicAlgCl (lw w)) ℂ (j0 w) (embLL0 D)
    ((card_padicAlgCl (lw w))) (hcard w)
  have hf : ∀ w x, ι w (κ w (emb0 w x)) = embLL0 D x := fun w x => by rw [hκemb, hι]
  have hf' : ∀ w x, ι w (κ w (emb0b w x)) = starRingEnd ℂ (embLL0 D x) := fun w x => by
    show ι w (κ w (emb0 w (st x))) = _
    rw [hf]
    exact D.starLL_cx (x : D.what₂.LL)
  have hκ : ∀ w (z : ℤ_[lw w]), κ w (algebraMap ↥(Loc.OL (K0 w)) (FractionRing ↥(Loc.OL (K0 w)))
      (algebraMap ℤ_[lw w] ↥(Loc.OL (K0 w)) z)) = algebraMap ℚ_[lw w] (PadicAlgCl (lw w)) (z : ℚ_[lw w]) := fun w z => by
    simp [κ, φ]
    rfl
  have hdel : ∀ w, (delAt D.host C (lw w)).ValuesIn 0 (embLL0 D) := fun w => by
    show (if lw w = D.host.pde then cf.del' else cf.del).ValuesIn 0 (embLL0 D)
    split_ifs
    · exact hV.del'
    · exact hV.del
  have hchar := fun w => hTw (lw w) ↥(Loc.OL (K0 w)) (hco w).snd.2.1 (κ w) (hκ w) (ι w) ↥D.LL0 (embLL0 D) (emb0 w) (emb0b w)
    (hf w) (hf' w) hV.mu0 hV.eta (hdel w) (pDC D.host (lw w)) (coe_pDC D.host (lw w))
  choose delta chi1 hdc using hchar

  choose RCG hgrp hfint art' res hRCG using GlobalTheory.RingCls.exists_ringClass_host hA D.R D.host D.what₂ D.nd cc
    (HeightOneSpectrum (𝓞 ↥D.LL0)) lw
  have hS0fin : ∀ w, ((placesOver D.host.E (lw w) ∪ (⋃ k, placesOver D.host.E (D.host.g k)) ∪
      placesOver D.host.E D.host.pde ∪ placesOver D.host.E D.host.pde') ∪ ↑Sx).Finite := fun w =>
    ((((placesOver_finite' D.host.E (lw w) (hF w).out.ne_zero).union (Set.finite_iUnion fun k =>
      placesOver_finite' D.host.E (D.host.g k) (D.host.g_prime k).ne_zero)).union
      (placesOver_finite' D.host.E D.host.pde D.host.pde_prime.ne_zero)).union
      (placesOver_finite' D.host.E D.host.pde' D.host.pde'_prime.ne_zero)).union Sx.finite_toSet
  let S0 : ∀ w, Finset (HeightOneSpectrum (𝓞 D.host.E)) := fun w => (hS0fin w).toFinset
  choose hOkfin zk hzk hOkgen using fun w k => ok_laws (lw w) (K0 w) (Lw w) k
  let T : TwR D.LL0 D.nd :=
    { cc := cc
      cc_cm := hcc
      Tw := HeightOneSpectrum (𝓞 ↥D.LL0)
      l := lw
      lPrime := hF
      O0 := fun w => ↥(Loc.OL (K0 w))
      crO0 := fun w => inferInstance
      twistBaseCoefficientRing_isDomain := fun w => inferInstance
      twistBaseCoefficientRing_isDVR := hdvr0
      algO0 := fun w => inferInstance
      twistBaseCoefficientRing_finite_padic := hfin0
      twistBaseCoefficientRing_residueField_finite := fun w => (hco w).snd.2.2.2.1
      topO0 := fun w => inferInstance
      twistBaseCoefficientRing_topologicalRing := fun w => inferInstance
      twistBaseCoefficientRing_isAdic := fun w => (hco w).snd.2.1
      emb0 := emb0
      emb0b := emb0b
      restX_coefficientEmbedding_conj := fun w x y h => by
        show emb0 w (st x) = emb0 w y
        congr 1
        exact Subtype.ext h.symm
      O := fun w => ↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w)))
      crO := fun w => inferInstance
      domO := fun w => inferInstance
      dvrO := hdvrO
      algO := fun w => (toO w).toAlgebra
      O_inj := fun w y y' h => by
        have h1 : ((toO w y : ℂ_[lw w])) = (toO w y' : ℂ_[lw w]) := congrArg Subtype.val h
        rw [htoO, htoO] at h1
        exact Subtype.ext (Subtype.ext ((algebraMap (PadicAlgCl (lw w)) ℂ_[lw w]).injective h1))
      O_l := fun w => by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        rintro ⟨u, hu⟩
        have h1 : ((u⁻¹ : (↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w))))ˣ) : ↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w)))) *
            ((lw w : ℕ) : ↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w)))) = 1 := by rw [← hu]; exact u.inv_mul
        have h2 := congrArg (fun z : ↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w))) => ‖(z : ℂ_[lw w])‖) h1
        simp only [Subring.coe_mul, Subring.coe_natCast, Subring.coe_one, norm_mul, norm_one] at h2
        have hu1 : ‖(((u⁻¹ : (↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w))))ˣ) : ↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w)))) : ℂ_[lw w])‖ ≤ 1 := by
          have hm := ((u⁻¹ : (↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w))))ˣ) : ↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w)))).2.2
          change _ ∈ PadicComplexInt (lw w) at hm
          rw [PadicComplexInt, Valuation.mem_valuationSubring_iff] at hm
          rw [PadicComplex.norm_eq_norm]
          exact (Valued.toNormedField.norm_le_one_iff).2 hm
        have hl1 : ‖((lw w : ℕ) : ℂ_[lw w])‖ < 1 := by
          rw [← map_natCast (algebraMap ℚ_[lw w] ℂ_[lw w]), norm_algebraMap']
          exact Padic.norm_p_lt_one
        nlinarith [norm_nonneg (((u⁻¹ : (↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w))))ˣ) : ↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w)))) : ℂ_[lw w]), norm_nonneg ((lw w : ℕ) : ℂ_[lw w])]
      topO := fun w => inferInstance
      trO := fun w => inferInstance
      O_adic := fun w => (hclc0 w).snd.2.2.1
      resO_ac := fun w => (hclc0 w).snd.1
      O_complete := fun w => (hclc0 w).snd.2.1
      Ok := fun w k => ↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w) ⊔ muK (lw w) k))
      crOk := fun w k => inferInstance
      domOk := fun w k => inferInstance
      dvrOk := hdvrOk
      algOk := fun w k => (Subring.inclusion (clC_mono (lw w) (le_sup_left : Kt (lw w) (K0 w) (Lw w) ≤ Kt (lw w) (K0 w) (Lw w) ⊔ muK (lw w) k))).toAlgebra
      Ok_inj := fun w k => Subring.inclusion_injective _
      Ok_fin := hOkfin
      zk := zk
      zk_prim := hzk
      Ok_gen := hOkgen
      pD := fun w => pDC D.host (lw w)
      pD_eq := fun w => coe_pDC D.host (lw w)
      delta := delta
      delta_open := fun w => (hdc w).2.2.1
      delta_anti := fun w => (hdc w).2.2.2.1
      delta_ram := fun w => (hdc w).2.2.2.2.1
      delta_15 := fun w => (hdc w).2.2.2.2.2.1
      delta_tame := fun w => (hdc w).2.2.2.2.2.2.1
      chi1 := chi1
      twistCharacterFamily_continuous := fun w => (hdc w).2.2.2.2.2.2.2.1
      twistCharacterFamily_unramified := fun w => (hdc w).2.2.2.2.2.2.2.2.1
      twistCharacterFamily_at_auxiliaryPlaces := fun w => (hdc w).2.2.2.2.2.2.2.2.2.1
      twistCharacterFamily_tame := fun w => (hdc w).2.2.2.2.2.2.2.2.2.2
      S0 := S0
      twistExcludedPlaces_contains_residueChar := fun w v hv => by
        show v ∈ ((hS0fin w).toFinset : Set _)
        rw [Set.Finite.coe_toFinset]
        exact Or.inl (Or.inl (Or.inl (Or.inl hv)))
      placesOver_subset_exceptional := fun w k v hv => by
        show v ∈ ((hS0fin w).toFinset : Set _)
        rw [Set.Finite.coe_toFinset]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨k, hv⟩))))
      primes_subset_exceptional := fun w v hv => by
        have h := coe_pDC D.host (lw w) ▸ (Finset.mem_coe.2 hv)
        rw [← Finset.mem_coe, Set.Finite.coe_toFinset]
        split_ifs at h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl (Or.inr h))
      RCG := RCG
      grpRCG := hgrp
      finRCG := hfint
      RCG_l := hRCG.1
      art := art'
      art_surj := hRCG.2.1
      art_cont := hRCG.2.2.1
      art_anti := hRCG.2.2.2.1
      art_unr := hRCG.2.2.2.2.1
      art_univ := hRCG.2.2.2.2.2.1
      res := res
      res_art := hRCG.2.2.2.2.2.2 }

  choose eO0 heO0 using fun w => exists_equiv_intOf (lw w) (K0 w)
  choose br hbr using fun w (v : PlE D.host) (hv : v ∈ placesOver D.host.E (lw w)) =>
    (hc0 (lw w) (j0 w)).2.2 (K0 w) (hb _ _) v hv
  have hcardC : ∀ w, Cardinal.aleph0 < Cardinal.mk ℂ_[lw w] := fun w => by
    rw [card_padicComplex, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  choose ι' hι' using fun w => exists_ringEquiv_over ↥D.LL0 ℂ_[lw w] ℂ
    ((algebraMap (PadicAlgCl (lw w)) ℂ_[lw w]).comp (j0 w)) (embLL0 D) (card_padicComplex (lw w)) (hcardC w)
  let toHC : HChar D.host.E → Formalism.L2.NC.HC D.host.E := fun χ => ⟨χ.1, χ.2.1, χ.2.2⟩
  let mu0H : ℕ → Formalism.L2.NC.HC D.host.E := fun n =>
    if h : 1 ≤ n ∧ n ≤ D.R.m then toHC (cf.mu0 ⟨n - 1, by omega⟩) else 1
  have hmu0H : ∀ j : Fin D.R.m, mu0H (j.1 + 1) = toHC (cf.mu0 j) := fun j => by
    simp only [mu0H]
    rw [dif_pos ⟨by omega, by omega⟩]
    congr 2
  let etaH := toHC cf.eta
  let delH : HeightOneSpectrum (𝓞 ↥D.LL0) → Formalism.L2.NC.HC D.host.E := fun w => toHC (cf.delAt (lw w))
  let mapO : ∀ w, FractionRing ↥(Loc.OL (K0 w)) →+* FractionRing ↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w))) := fun w =>
    @IsFractionRing.map _ _ _ _ _ _ _ _ _ _ _ _ _ (toO w) (T.O_inj w)
  let liftC : ∀ w, FractionRing ↥(clC (lw w) (Kt (lw w) (K0 w) (Lw w))) →+* ℂ_[lw w] := fun w =>
    IsFractionRing.lift (g := (clC (lw w) (Kt (lw w) (K0 w) (Lw w))).subtype) Subtype.val_injective
  have hφalg : ∀ w (y : ↥(Loc.OL (K0 w))), φ w (algebraMap ↥(Loc.OL (K0 w)) (FractionRing ↥(Loc.OL (K0 w))) y) =
      (y : ↥(K0 w).1) := fun w y => by simp [φ]
  have hκy : ∀ w (y : ↥(Loc.OL (K0 w))), κ w (algebraMap ↥(Loc.OL (K0 w)) (FractionRing ↥(Loc.OL (K0 w))) y) =
      ((y : ↥(K0 w).1) : PadicAlgCl (lw w)) := fun w y => by
    show (((φ w) (algebraMap _ _ y) : ↥(K0 w).1) : PadicAlgCl (lw w)) = _
    rw [hφalg]
  have hemb0 : ∀ w x, φ w (emb0 w x) = jK w x := fun w x => by simp [emb0]
  have hlm : ∀ w z, liftC w (mapO w z) = algebraMap (PadicAlgCl (lw w)) ℂ_[lw w] (κ w z) := fun w z => by
    have h := IsLocalization.ringHom_ext (nonZeroDivisors ↥(Loc.OL (K0 w)))
      (j := (liftC w).comp (mapO w)) (k := (algebraMap (PadicAlgCl (lw w)) ℂ_[lw w]).comp (κ w)) (RingHom.ext fun y => by
        simp only [RingHom.comp_apply]
        rw [hκy]
        simp only [mapO, liftC, IsFractionRing.map, IsLocalization.map_eq, IsFractionRing.lift_algebraMap]
        erw [IsFractionRing.lift_algebraMap]
        exact htoO w y)
    exact DFunLike.congr_fun h z
  let Sp : RingSpec D cf b0 b1 Sx T :=
    { eTw := Equiv.refl _
      pl_emb := fun w => ⟨(hlw w).2, fun x => by
        show x ∈ w.asIdeal ↔ _
        rw [hJ (lw w) w (hlw w).2 x]
        constructor
        · intro hx
          let z : ↥(K0 w).1 := ⟨j0 w x, hj0K w x⟩
          have hz : z ∈ Loc.OL (K0 w) := (mem_OL_iff _ _ z).2 hx.le
          refine ⟨⟨z, hz⟩, (mem_maximalIdeal_OL_iff _ _ _).2 hx, ?_⟩
          apply (φ w).injective
          rw [hφalg, hemb0]
          rfl
        · rintro ⟨y, hy, e⟩
          have e2 : ((φ w (algebraMap _ _ y) : ↥(K0 w).1) : PadicAlgCl (lw w)) = ((φ w (emb0 w x) : ↥(K0 w).1) : PadicAlgCl (lw w)) :=
            congrArg (fun t => ((φ w t : ↥(K0 w).1) : PadicAlgCl (lw w))) e
          rw [hφalg, hemb0] at e2
          rw [(mem_maximalIdeal_OL_iff _ _ _)] at hy
          rw [← show ((jK w x : ↥(K0 w).1) : PadicAlgCl (lw w)) = j0 w x from rfl, ← e2]
          exact hy⟩
      K0 := K0
      eO0 := eO0
      j0 := j0
      Lw := Lw
      eO := fun w => RingEquiv.refl _
      eOk := fun w k => RingEquiv.refl _
      iCq := fun w => (ι' w).toRingHom.comp (liftC w)
      ringSpec_baseExtension_lowerBound := fun w => le_rfl
      Lw_big := fun w => le_rfl
      ringSpec_baseIntegersEquiv_algebraMap := fun w z => by
        rw [heO0, ← hκ w z, hκy]
      ringSpec_baseEmbedding_compatible := fun w x y z hz => by
        have key : ∀ a b : FractionRing ↥(Loc.OL (K0 w)), a = b ↔ ((φ w a : ↥(K0 w).1) : PadicAlgCl (lw w)) = ((φ w b : ↥(K0 w).1) : PadicAlgCl (lw w)) :=
          fun a b => ⟨fun h => h ▸ rfl, fun h => (φ w).injective (Subtype.ext h)⟩
        have hjK : ((jK w x : ↥(K0 w).1) : PadicAlgCl (lw w)) = j0 w x := rfl
        rw [key, map_mul, hemb0, hφalg, hφalg, heO0, heO0, IntermediateField.coe_mul, hjK]
      eO_alg := fun w y => by
        rw [RingEquiv.refl_apply, RingHom.algebraMap_toAlgebra, htoO, heO0]
      eOk_alg := fun w k x => by simp only [RingEquiv.refl_apply]; exact Subring.coe_inclusion _ x
      mu_g := fun w k _ => ((hc0 (lw w) (j0 w)).2.1.trans (hb _ _)).trans (le_sup_left.trans le_sup_left)
      ringSpec_excludedPlaces_eq := fun w => Set.Finite.coe_toFinset _
      br := br
      br_ind := hbr
      mu0H := mu0H
      etaH := etaH
      delH := delH
      embO := fun w b => (mapO w).comp (if b then emb0 w else emb0b w)
      del_fix := fun s s' h => by
        change pDC D.host (lw s) = pDC D.host (lw s') at h
        have h' := congrArg (fun F : Finset (PlE D.host) => (F : Set (PlE D.host))) h
        simp only [coe_pDC] at h'
        simp only [delH, CharFrame.delAt]
        split_ifs at h' ⊢ with h1 h2 h2
        · rfl
        · exact absurd (placesOver_inj _ D.host.pde'_prime D.host.pde_prime h') D.host.pde_ne.symm
        · exact absurd (placesOver_inj _ D.host.pde_prime D.host.pde'_prime h') D.host.pde_ne
        · rfl
      delta := fun s => read_of_isGal ha (hdc s).1 D.nd.plOm.1 D.nd.plOm.2 (emb0 s) (embLL0 D) (hf s) (delH s) 0
        (vals_zero (embLL0 D) _ (hdel s) (delH s) rfl)
      chi1 := fun s j b h1 h2 => by
        obtain ⟨j', rfl⟩ : ∃ j' : Fin D.R.m, j = j'.1 + 1 := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
        obtain ⟨n, hn⟩ := (hdc s).2.1 j' b
        show Formalism.L2.NC.Read D.nd.plOm.1 (chi1 s (j'.1 + 1) b) _ (if b then emb0 s else emb0b s) (embLL0 D) (mu0H (j'.1 + 1) * delH s * etaH⁻¹) _
        rw [hmu0H]
        refine read_of_isGal ha hn D.nd.plOm.1 D.nd.plOm.2 _ (embLL0 D) ?_ _ _
          (vals_block (embLL0 D) _ _ ((almostIn_of_valuesIn (hV.mu0 j')).mul (almostIn_of_valuesIn (hdel s))) hV.eta
            (GlobalTheory.TameLabels.odd_r D.R) _ _ rfl rfl)
        intro x
        cases b
        · rw [sideIso_false]
          simp only [Bool.false_eq_true, if_false]
          rw [hf', Complex.conj_conj]
        · exact hf s x
      ringSpec_sidedEmbedding_fixedField := fun s b x y h => by
        show mapO s ((if b then emb0 s else emb0b s) x) = _
        rw [← h]
        exact IsLocalization.map_eq _ _
      etaT_unr := fun P => ((hc_at cf.eta etaH rfl P).2).1 (cf.isEta.unr P)
      etaT_inf := eta_unitArg D.host cf.eta cf.isEta etaH rfl
      eta_eq := fun x => rfl
      ringSpec_normalisedCharacter_eq := fun j x => by rw [hmu0H]
      del_eq := fun s x => rfl
      iCq_embO := fun s x => by
        show ι' s (liftC s (mapO s (emb0 s x))) = _
        rw [hlm, hκemb, ← RingHom.comp_apply, hι']
        rfl
      embO_star := fun s x y h => by
        show mapO s (emb0 s (st x)) = mapO s (emb0 s y)
        congr 2
        exact Subtype.ext h.symm
      deltaRead := fun s v hv hu B σ hB hσ => by
        obtain ⟨y, hy⟩ := hdel s v hu
        refine ⟨y⁻¹, ?_, frob_read ha (hdc s).1 (emb0 s) (embLL0 D) (hf s) (Or.inl hv) hu hB hσ ?_⟩
        · show embLL0 D y⁻¹ = _
          rw [map_inv₀, hy, Units.val_inv_eq_inv_val]
          simp [HChar.valTw]
          rfl
        · rw [map_inv₀, hy]
          simp [HChar.valTw] }
  exact ⟨T, Sp, fun i => ⟨rfl, rfl, rfl⟩⟩
end GlobalTheory.TwRing
