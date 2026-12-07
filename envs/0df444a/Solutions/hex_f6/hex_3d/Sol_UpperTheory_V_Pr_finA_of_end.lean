-- Prove2me | solution 1 for UpperTheory.V.Pr.finA_of_end
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:54:42.498091+00:00
-- url     : https://prove2.me/submissions/32f74945-9989-47a2-a582-2ef00d495337

import Definitions.hex_3e.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_RatTorsionFree
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_5a.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_TriangularOfReducibleRankThree
import Definitions.hex_66.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_FinCrit
import Definitions.hex_4b.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ConstOfChar
import Definitions.hex_95.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ConjTor
import Definitions.hex_36.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DatFacts
import Definitions.hex_3a.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoordGrading
import Definitions.hex_87.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocGood
import Definitions.hex_f7.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_GfResZpow
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_58.hex_40.Thm_Formalism_HC_An_Induces_unique
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_7e.hex_ff.Thm_Formalism_IrreducibleCountingLemmas_Z_BN_Kills_mul_left
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_fb.hex_2d.Thm_GlobalTheory_CoeffBC_IsCoord_sum
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_4f.hex_4e.Thm_GlobalTheory_ExpImage_Lifts_unique
import Theorems.hex_cf.hex_7f.Thm_GlobalTheory_ExpImage_Solv_sum
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_e6.hex_da.Thm_GlobalTheory_FundCont_LatCont_sum
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_LocLanglands_HasExponent_unique
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete
import Theorems.hex_3e.hex_4a.Thm_GlobalTheory_Pst_IsInduced_unique
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Pst_IsModel_unique
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c6.hex_7a.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_unique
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
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_3b.hex_50.Thm_ReciprocityTheory_Coh_InflationTransgression_cj_coe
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_dc.hex_77.Thm_UpperTheory_V_Alg_coord_grading
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_53.hex_6d.Thm_UpperTheory_V_Loc_Dat3_IsType_conj
import Theorems.hex_60.hex_b7.Thm_UpperTheory_V_Loc_PosPhi_ctr_tmul
import Theorems.hex_e1.hex_5e.Thm_UpperTheory_V_Loc_locGood
import Theorems.hex_26.hex_5a.Thm_UpperTheory_V_Pr_constOfChar
import Theorems.hex_ac.hex_a4.Thm_UpperTheory_V_Pr_finCrit
import Theorems.hex_b3.hex_d3.Thm_UpperTheory_V_Pr_ordPt_of_gd
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_58.hex_2e.Thm_UpperTheory_V_U3_conjBy_tor
import Theorems.hex_c9.hex_fb.Thm_UpperTheory_V_U3_dat_facts
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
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
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.CrysExt.incl_tmul
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.GalOfCusp.compNorm_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.Coh.InflationTransgression.cj_coe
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single
attribute [local simp] UpperTheory.V.Loc.PosPhi.ctr_tmul
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing UpperTheory.V.Pr.IsCD.complete
  UpperTheory.V.Pr.IsCD.fin UpperTheory.V.Pr.IsCD.isLocalHom
section Gen
open UpperTheory.V.Alg
variable {O : Type} [CommRing O] [IsLocalRing O] {Γ : Type} [Group Γ]
private theorem gf_congOne {R : Type} [CommRing R] [Algebra O R] [IsCO O R]
    (t : Rˣ) (ht : res O R t = 1) : CongOne (maximalIdeal R) (tor R t) := by
  intro a b
  rw [Matrix.sub_apply, tor_val]
  by_cases h : a = b
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← res_eq_zero_iff O, map_sub, gf_res_zpow t ht, map_one,
      sub_self]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h, sub_self]
    exact zero_mem _
private theorem gf_bar (η : Γ →* ℤˣ) (Ψ : Γ →* Oˣ) (g : Γ) (a b : Fin 3) :
    (r0 η (barChar O Ψ) g).mat a b = residue O ((r0 η Ψ g).mat a b) := by
  simp only [GG.mat, unitaryThreeReflection_left, tor_val, Matrix.diagonal_apply]
  split_ifs
  · exact (congrArg Units.val (map_zpow (Units.map (residue O).toMonoidHom) (Ψ g) (wt1 a))).symm
  · simp
omit [IsLocalRing O] in
private theorem gf_off (η : Γ →* ℤˣ) (Ψ : Γ →* Oˣ) (g : Γ) (a b : Fin 3) (h : wt a b ≠ 0) :
    (r0 η Ψ g).mat a b = 0 := by
  simp only [GG.mat, unitaryThreeReflection_left, tor_val]
  exact Matrix.diagonal_apply_ne _ (by rintro rfl; exact h (sub_self _))
private theorem gf_pres [IsDomain O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [TopologicalSpace Γ]
    {H : Type} [Group H] [TopologicalSpace H] {η : Γ →* ℤˣ} {Ψ : Γ →* Oˣ} {N : Set Γ} {ι : H →* Γ}
    {hι : Continuous ι} {U : Univ (GCond.noCondition O (η.comp ι) (Ψ.comp ι))} {I : Ideal U.R} {c g₁ : Γ}
    (hI : ConjStable U I) (S : SRing N hι U I c g₁) :
    ∃ W : WPres O ℤ S.R, (∀ i, W.z i ∈ maximalIdeal S.R) ∧
      (∀ i, ∃ g a b, W.z i = (S.r.hom g).mat a b - algebraMap O _ ((r0 η Ψ g).mat a b) ∧ W.wt i = wt a b) ∧
      ∀ g a b, (S.r.hom g).mat a b ∈ W.part (wt a b) := by
  have hm : ∀ g a b, (S.r.hom g).mat a b - algebraMap O _ ((r0 η Ψ g).mat a b) ∈ maximalIdeal S.R := by
    intro g a b
    rw [← res_eq_zero_iff O, map_sub, AlgHom.commutes, sub_eq_zero]
    exact (congrArg (fun x => GG.mat x a b) (S.r.red g)).trans (gf_bar η Ψ g a b)
  obtain ⟨W, u, hu, he⟩ := coord_grading O ℤ S.R (Γ × Fin 3 × Fin 3)
    (fun s => (S.r.hom s.1).mat s.2.1 s.2.2 - algebraMap O _ ((r0 η Ψ s.1).mat s.2.1 s.2.2))
    (fun s => wt s.2.1 s.2.2) (fun s => hm _ _ _)
    (fun R' _ _ _ f f' h => by
      have h1 : S.r.map f = S.r.map f' := by
        refine GLift.ext (MonoidHom.ext fun g => SemidirectProduct.ext (Units.ext ?_) rfl)
        ext a b
        have := h (g, a, b)
        simp only [map_sub, AlgHom.commutes, sub_left_inj] at this
        exact this
      exact ((S.rep R').2 _ ((S.rep R').1 f')).unique h1 rfl)
    (fun R' _ _ _ f t ht => by
      obtain ⟨h1, h2, h3⟩ := (S.rep R').1 f
      obtain ⟨f', hf', -⟩ := (S.rep R').2 (gf_torLift (S.r.map f) (t (Multiplicative.ofAdd 1)) (ht _))
        ⟨(conjBy_tor _ _).2.2.1 c g₁ h1, fun g hg => by
          show MulAut.conj _ ((S.r.map f).hom g) = 1
          rw [h2 g hg, map_one],
          hI R' ((S.r.map f).comap ι hι) _ _ (gf_congOne _ (ht _)) rfl h3⟩
      have htj : ∀ j : ℤ, t (Multiplicative.ofAdd 1) ^ j = t (Multiplicative.ofAdd j) := fun j => by
        rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
      refine ⟨f', fun ⟨g, a, b⟩ => ?_⟩
      dsimp only
      have e := (conjBy_tor (S.r.map f).hom (t (Multiplicative.ofAdd 1))).1 g a b
      have e' : f' ((S.r.hom g).mat a b) = _ := (congrArg (fun x => (x.hom g).mat a b) hf').trans e
      rw [map_sub, map_sub f, AlgHom.commutes, AlgHom.commutes, e', htj, mul_sub]
      congr 1
      by_cases hab : wt a b = 0
      · simp [hab]
      · simp [gf_off η Ψ g a b hab])
  refine ⟨W, fun i => (hu i).1 ▸ hm _ _ _, fun i => ⟨(u i).1, (u i).2.1, (u i).2.2, hu i⟩, fun g a b => ?_⟩
  have h1 := he (g, a, b)
  have h2 : algebraMap O S.R ((r0 η Ψ g).mat a b) ∈ W.part (wt a b) := by
    by_cases hab : wt a b = 0
    · rw [hab, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (SetLike.GradedOne.one_mem : (1 : S.R) ∈ W.part 0)
    · rw [gf_off η Ψ g a b hab, map_zero]
      exact zero_mem _
  simpa only [sub_add_cancel] using add_mem h1 h2
omit [IsLocalRing O] in
private theorem gf_fin [IsNoetherianRing O] {R : Type} [CommRing R] [Algebra O R] (W : WPres O ℤ R)
    (r : Γ →* GG 3 R) (h : ∀ g a b, (r g).mat a b ∈ W.part (wt a b)) (hf : Module.Finite O (W.part 0)) :
    Module.Finite O (weightZeroSubalgebra O r) := by
  have h1 : ∀ L : List (Γ × Fin 3 × Fin 3),
      (L.map fun s => (r s.1).mat s.2.1 s.2.2).prod ∈ W.part (L.map fun s => wt s.2.1 s.2.2).sum := by
    intro L
    induction L with
    | nil => exact (SetLike.GradedOne.one_mem : (1 : R) ∈ W.part 0)
    | cons s L ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact SetLike.GradedMul.mul_mem (h _ _ _) ih
  let P : Subalgebra O R := (W.part 0).toSubalgebra (SetLike.GradedOne.one_mem : (1 : R) ∈ W.part 0)
    fun x y hx hy => by simpa using (SetLike.GradedMul.mul_mem hx hy : x * y ∈ W.part (0 + 0))
  have h2 : weightZeroSubalgebra O r ≤ P := Algebra.adjoin_le (by
    rintro x ⟨L, hL, rfl⟩
    have := h1 L
    rw [hL] at this
    exact this)
  have h3 : (weightZeroSubalgebra O r).toSubmodule ≤ W.part 0 := h2
  exact Module.Finite.of_injective (Submodule.inclusion h3) (Submodule.inclusion_injective h3)
private theorem diag_eq_and_triangular_of_charpoly_eq [Finite (ResidueField O)] (h2 : IsUnit (2 : O)) {A : Type} [CommRing A] [IsDomain A]
    [IsLocalRing A] [Algebra O A] (h0 : ∀ a ∈ maximalIdeal O, algebraMap O A a = 0) {η : Γ →* ℤˣ} {Ψ : Γ →* Oˣ}
    {c g₁ : Γ} (hM : Marks η Ψ c g₁) (r : Γ →* GG 3 A) (hr : UnitaryThreeInertia.Red η Ψ r) (hN : Normalised c g₁ r)
    (U : Subgroup Γ) (hU : U.FiniteIndex)
    (hc : ∀ g ∈ U, η g = 1 → (r g).mat.charpoly = (((r0 η Ψ g).mat).map (algebraMap O A)).charpoly) :
    (∀ g a, (r g).mat a a = algebraMap O A ((r0 η Ψ g).mat a a)) ∧
      ((∀ g a b, wt a b < 0 → (r g).mat a b = 0) ∨ ∀ g a b, 0 < wt a b → (r g).mat a b = 0) := by
  letI : Algebra (ResidueField O) A := (Ideal.Quotient.lift (maximalIdeal O) (algebraMap O A) h0).toAlgebra
  have e : ∀ g a b, algebraMap (ResidueField O) A ((r0 η (barChar O Ψ) g).mat a b) =
      algebraMap O A ((r0 η Ψ g).mat a b) := fun g a b => by
    rw [gf_bar]
    rfl
  have e' : ∀ g, ((r0 η (barChar O Ψ) g).mat).map (algebraMap (ResidueField O) A) =
      ((r0 η Ψ g).mat).map (algebraMap O A) := fun g => Matrix.ext (e g)
  have h2' : (2 : ResidueField O) ≠ 0 := by
    have := (h2.map (residue O)).ne_zero
    rwa [map_ofNat] at this
  have hM' : Marks η (barChar O Ψ) c g₁ := by
    refine ⟨hM.csq, hM.ηc, ?_, hM.ηg, ?_⟩
    · show Units.map _ (Ψ c) = 1
      rw [hM.Ψc, map_one]
    · have := hM.Ψg.map (residue O)
      rw [map_sub, map_pow, map_one] at this
      exact this
  obtain ⟨hT, hd⟩ := constOfChar Γ (ResidueField O) A h2' η (barChar O Ψ) c g₁ hM' r hr.mult
    (fun g => e' g ▸ hr.red g) hN U hU fun g hg hη => e' g ▸ hc g hg hη
  have key : ∀ g, ∃ g' ∈ η.ker, (r g).mat = (r g').mat := by
    intro g
    rcases Int.units_eq_one_or (η g) with hg | hg
    · exact ⟨g, hg, rfl⟩
    · have hl : (r c).left = 1 := Units.ext hN.atc
      refine ⟨g * c, by rw [MonoidHom.mem_ker, map_mul, hg, hM.ηc]; rfl, ?_⟩
      rw [map_mul, GG.mat, GG.mat, SemidirectProduct.mul_left, hl, map_one, mul_one]
  refine ⟨fun g a => (hd g a).trans (e g a a), hT.imp (fun h g a b hab => ?_) fun h g a b hab => ?_⟩ <;>
  · obtain ⟨g', hg', e⟩ := key g
    rw [e]
    exact h g' hg' a b hab
end Gen
end

set_option autoImplicit false
open NumberField IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Aut UpperTheory.V.Pr UpperTheory.V
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing UpperTheory.V.Pr.IsCD.complete
  UpperTheory.V.Pr.IsCD.fin UpperTheory.V.Pr.IsCD.isLocalHom
namespace UpperTheory.V.Pr
theorem _root_.solution :
    Loc.LocalPublishedTheorems → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) (g₁ : G ℚ Ω), D.Marked g₁ →
    ∀ (B : ValuationSubring Ω), (∀ x, x ∈ B ↔ ‖D.j x‖ ≤ 1) → FinEnd l D.η D.Ψ D.cc g₁ B → FinA D g₁ := by
  intro hP Ω _ _ _ K _ _ _ l _ c N _ e ψ D g₁ hM B hB ⟨V, hV, hE⟩ U S
  obtain ⟨W, hz, hw, hp⟩ := gf_pres (Loc.locGood hP D.loc U).conj S
  refine gf_fin W _ hp (finCrit c.O S.R W hz fun A _ _ hA f hf h0 => ?_)
  haveI := hA.toIsDomain
  haveI := hA.toIsDiscreteValuationRing
  haveI := hA.complete
  have hO := ordPt_of_gd hP D g₁ hM U S B hB A f hf
  obtain ⟨hd, hT⟩ := diag_eq_and_triangular_of_charpoly_eq (dat_facts D).2.2.2.2.2.2.1 h0 hM _ hO.red hO.norm V hV (hE A h0 _ hO)
  refine ⟨fun i hi => ?_, hT.imp (fun h i hi => ?_) fun h i hi => ?_⟩
  · obtain ⟨g, a, b, e1, e2⟩ := hw i
    obtain rfl : a = b := by
      rw [e2] at hi
      revert hi
      fin_cases a <;> fin_cases b <;> decide
    rw [e1, map_sub, AlgHom.commutes, sub_eq_zero]
    exact hd g a
  · obtain ⟨g, a, b, e1, e2⟩ := hw i
    rw [e2] at hi
    rw [e1, gf_off _ _ g a b hi.ne, map_zero, sub_zero]
    exact h g a b hi
  · obtain ⟨g, a, b, e1, e2⟩ := hw i
    rw [e2] at hi
    rw [e1, gf_off _ _ g a b hi.ne', map_zero, sub_zero]
    exact h g a b hi
end UpperTheory.V.Pr
