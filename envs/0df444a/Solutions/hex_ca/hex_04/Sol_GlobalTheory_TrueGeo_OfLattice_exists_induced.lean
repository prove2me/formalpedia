-- Prove2me | solution 1 for GlobalTheory.TrueGeo.OfLattice.exists_induced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:02:13.014596+00:00
-- url     : https://prove2.me/submissions/8a282e5a-ef5e-4859-b54c-fdfc2667735e

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Theorems.hex_19.hex_c1.Thm_GlobalTheory_TrueGeo_OfLattice_semiPosReg_combWeight
import Theorems.hex_0b.hex_34.Thm_GlobalTheory_TrueGeo_OfLattice_nefFib_of_isGenerated
import Theorems.hex_4c.hex_db.Thm_GlobalTheory_TrueGeo_OfLattice_exists_model_sections
import Theorems.hex_8e.hex_65.Thm_GlobalTheory_TrueGeo_OfLattice_valAt_secPull
import Theorems.hex_f6.hex_b4.Thm_GlobalTheory_TrueGeo_OfLattice_extEmb_comp
import Theorems.hex_42.hex_db.Thm_GlobalTheory_TrueGeo_OfLattice_extEmb_eq
import Theorems.hex_dc.hex_1c.Thm_GlobalTheory_TrueGeo_OfLattice_frameAt_conj
import Theorems.hex_92.hex_92.Thm_GlobalTheory_TrueGeo_OfLattice_exists_frame_ne_zero
import Theorems.hex_d5.hex_36.Thm_GlobalTheory_TrueGeo_OfLattice_exists_generatesAt
import Theorems.hex_b3.hex_d0.Thm_GlobalTheory_TrueGeo_OfLattice_iSup_lattice
import Theorems.hex_21.hex_1e.Thm_GlobalTheory_TrueGeo_OfLattice_pn_mPow_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_82.hex_8f.Thm_GlobalTheory_Cartier_CartierDiv_isEqn_iff_generatesAt_inv
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_e1.hex_77.Thm_GlobalTheory_CxPts_ev_one
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_f8.hex_50.Thm_GlobalTheory_ProjVar_CxExt_lift_of
import Theorems.hex_a9.hex_97.Thm_GlobalTheory_ProjVar_CxExt_map_of
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_8b.hex_d4.Thm_GlobalTheory_TrueGeo_OfModel_le_chart
import Theorems.hex_57.hex_16.Thm_GlobalTheory_TrueGeo_OfModel_pn_mPow_one
import Theorems.hex_c6.hex_f9.Thm_GlobalTheory_TrueGeo_OfModel_valAt_mul
import Theorems.hex_e9.hex_32.Thm_GlobalTheory_TrueGeo_OfModel_w_unit
import Theorems.hex_aa.hex_89.Thm_GlobalTheory_TrueGeo_SmallSec_ratVal_eq_valAt
import Theorems.hex_3f.hex_07.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_mul
import Theorems.hex_63.hex_92.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_ne_zero
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_3d.hex_a0.Thm_GlobalTheory_isGenerated_of_finite
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_13.hex_18.Thm_GlobalTheory_mem_nonzeroLocus_iff_basicOpen
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0d.hex_88.Thm_ReciprocityTheory_Gal_mem_riemannRochSpace_iff_regularAt_everywhere
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.ProjVar.CxExt.lift_of
attribute [local simp] GlobalTheory.ProjVar.CxExt.map_of
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V leviV)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.ChartGlue
open scoped ContDiff
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.OfLattice
variable {F : Type} [Field F] [NumberField F]
variable [StarRing F]
namespace GlobalTheory.TrueGeo.OfLattice
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [StarRing F] (C : CxSt F) (Y : Var F) (Δ : Y.Dv)
    (W : HLat F) (ι : W.V →ₗ[F] Y.Fn), W.Good →
    (∀ v : InfinitePlace F, v.IsReal → ∃ U ∈ Matrix.unitaryGroup W.ι ℂ, (W.X v).map (starRingEnd ℂ) = W.X v * U) →
    (∀ x, ι x ∈ Y.H0 Δ) → Y.bpf Δ (Set.range ι) →
    ∃ (M : TrueGeo.Model Y) (L : HermLB M.p), (ofW C Y Δ W ι).Induced M L 1 0 ∧ ArInt.NefFib L ∧ L.SemiPos Y.dim := by
  intro F _ _ _ C Y Δ W ι hW hreal hι hb
  obtain ⟨n, u₀, hu₀⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hW.2.1
  let u : Fin (n + 1) → W.V := Fin.cons 0 u₀
  have hu : Submodule.span (𝓞 F) (Set.range u) = W.L := by
    rw [Fin.range_cons, Submodule.span_insert_zero, hu₀]
  have hu' : Submodule.span F (Set.range u) = ⊤ := by
    rw [← hW.2.2, ← hu, Submodule.span_span_of_tower]
  have hgen := exists_generatesAt ι hb u hu'
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun F).1 (hu'.ge (Submodule.mem_top : W.b j ∈ ⊤))
  obtain ⟨M, B, hB, s, r, hs, hr, hv⟩ := exists_model_sections Y Δ (fun a => ⟨ι (u a), hι _⟩) hgen
  have val {K : Type} [Field K] (y : Sp K ⟶ Y.X) {i : (B.pull M.j).ι} (hi : below y ∈ (B.pull M.j).U i) (a) :
      valAt y (ι (u a) * r i) = valR (y ≫ M.j) (B.U (i PUnit.unit)) ((s a).f (i PUnit.unit)) :=
    (congrArg _ (hv a i (gen_mem hi))).trans (valAt_secPull y M (s a) hi)
  let A (τ : F →+* ℂ) : Matrix (Fin (n + 1)) W.ι ℂ := Matrix.of (fun a j => τ (c j a)) * frameAt W τ
  have comb (τ : F →+* ℂ) (y : Pts Y τ) {i : (B.pull M.j).ι} (hi : under y ∈ (B.pull M.j).U i) (b : W.ι) :
      ∑ a, A τ a b * valR (y.1 ≫ M.j) (B.U (i PUnit.unit)) ((s a).f (i PUnit.unit)) =
        ∑ j, frameAt W τ j b * evalSec y.1 y.2 (hr.isEqn i _ hi) ι hι (W.b j) := by
    simp only [A, Matrix.mul_apply, Matrix.of_apply, ← hc, map_sum, map_smulₛₗ, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum, ← val y.1 hi]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [mul_comm (τ _), mul_assoc]; rfl)
  have nz (τ : F →+* ℂ) (y : Pts Y τ) {i : (B.pull M.j).ι} (hi : under y ∈ (B.pull M.j).U i) :
      ∃ b, ∑ j, frameAt W τ j b * evalSec y.1 y.2 (hr.isEqn i _ hi) ι hι (W.b j) ≠ 0 :=
    exists_frame_ne_zero hW τ _ (have ⟨a, ha⟩ := hgen (under y)
      ⟨u a, SmallSec.valAt_ne_zero ((hr.isEqn i _ hi).generatesAt_iff.1 ha)⟩)
  have hz (σ : 𝓞 F →+* ℂ) : Weight.NoCommonZero fun b => ∑ a, A (extEmb σ) a b • secVal M.p σ (s a) := by
    intro i y' hy'
    have w : y'.1 ≫ M.p = spMap (extEmb σ) ≫ spMap (algebraMap (𝓞 F) F) := by
      rw [y'.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp, extEmb_comp]
    let y : Pts Y (extEmb σ) := ⟨M.pb.lift y'.1 _ w, M.pb.lift_snd _ _ _⟩
    have e : y.1 ≫ M.j = y'.1 := M.pb.lift_fst _ _ _
    have hi : under y ∈ (B.pull M.j).U fun _ => i := (pull_U B M.j _).ge (by
      change (y.1 ≫ M.j) _ ∈ B.U i
      rw [e]
      exact mem_ptsIn.1 hy')
    obtain ⟨b, hb⟩ := nz _ y hi
    rw [← comb _ y hi, e] at hb
    refine ⟨b, ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact hb
  have hcj (σ : 𝓞 F →+* ℂ) : ∃ U ∈ Matrix.unitaryGroup W.ι ℂ,
      A (extEmb ((starRingEnd ℂ).comp σ)) = (A (extEmb σ)).map (starRingEnd ℂ) * U := by
    obtain ⟨U, hU, e⟩ := frameAt_conj W hreal (extEmb σ)
    refine ⟨U, hU, ?_⟩
    rw [extEmb_eq (τ := (starRingEnd ℂ).comp (extEmb σ)) (by rw [RingHom.comp_assoc, extEmb_comp])]
    simp only [A]
    rw [e, Matrix.map_mul, Matrix.mul_assoc]
    rfl
  refine ⟨M, combHerm hB s (fun σ => A (extEmb σ)) hz hcj, ⟨by simp, r, ?_, ?_, ?_⟩,
    nefFib_of_isGenerated M.ar _ (isGenerated_of_finite s hs), fun σ => semiPosReg_combWeight hB s _ (hz σ) _⟩
  · change Presents (1 • Δ) _ _
    rwa [one_nsmul]
  · intro σ y y' i f hy hi hf
    have h₁ := hr.isEqn i _ hi
    have e₁ (j : W.ι) : ratVal (ι (W.b j) * (r i : Y.Fn)) y = evalSec y.1 y.2 h₁ ι hι (W.b j) :=
      SmallSec.ratVal_eq_valAt y (h₁.regularAt_iff.1 (Var.mem_riemannRochSpace_iff_regularAt_everywhere.1 (hι _) _))
    have hpos : 0 < ∑ b, ‖∑ j, frameAt W σ j b * evalSec y.1 y.2 h₁ ι hι (W.b j)‖ ^ 2 := by
      obtain ⟨b, hb⟩ := nz σ y hi
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨b, Finset.mem_univ b, by positivity⟩
    have h₂ := C.pn_fs Y σ Δ (fun j => ι (W.b j)) (frameAt W σ) (r i : Y.Fn)⁻¹ y (r i) h₁ (fun _ => hι _)
      (CartierDiv.isEqn_iff_generatesAt_inv.1 h₁).regularAt (by simp only [e₁]; exact hpos.ne')
    have h₃ : ratVal (1 : Y.Fn) y = 1 := by
      have e := ratVal_fnOf (y := y) CxPts.mem_ptsIn_top trivial 1
      rwa [map_one, CxPts.ev_one CxPts.mem_ptsIn_top] at e
    simp only [e₁, inv_mul_cancel₀ (r i).ne_zero, h₃, norm_one, one_pow] at h₂
    have h₄ := (combWeight_φ hB s _ (hz (σ.comp (algebraMap (𝓞 F) F))) (i PUnit.unit) y').trans
      (show _ = Real.log (∑ b, ‖∑ j, frameAt W σ j b * evalSec y.1 y.2 h₁ ι hι (W.b j)‖ ^ 2) by
        rw [hy, extEmb_eq (τ := σ) rfl]
        simp only [← comb σ y hi])
    have h₅ := pn_mPow_one C σ ((ofW C Y Δ W ι).m σ) y h₁ hf
    change Real.exp (-(2 * (1 : ℕ) * (1 : ℕ) * 0)) * _ = _ * Real.exp (-(combWeight hB s _ (hz _)).φ _ _)
    rw [h₄, mul_zero, neg_zero, Real.exp_zero, one_mul, Real.exp_neg, Real.exp_log hpos, ← one_div, ← h₂]
    exact h₅
  · intro v e y yt i h hi
    have hy : below y.1 ∈ (B.pull M.j).U i := OfModel.le_chart M B e y yt h hi trivial
    have h₁ := hr.isEqn i _ hy
    have h₂ : Δ.IsEqn (below y.1) (eqn Δ (below y.1)) := (Δ.exists_isEqn _).choose_spec
    have h₃ := h₁.iff_unitAt.1 h₂
    have e₁ (a) : evalSec y.1 y.2 h₁ ι hι (u a) = (valR yt (B.U (i PUnit.unit)) ((s a).f (i PUnit.unit)) : e.O) := by
      refine (val y.1 hy a).trans ?_
      rw [← h]
      exact Points.valR_spMap_comp e.O.subtype yt _ hi _
    have e₂ : ∃ a, e.w (evalSec y.1 y.2 h₁ ι hι (u a)) = 1 := by
      obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (hs.ge (Opens.mem_top (yt (IsLocalRing.closedPoint e.O))))
      refine ⟨a, (congrArg e.w (e₁ a)).trans (OfModel.w_unit e ?_)⟩
      exact (Points.le_preimage_basicOpen_iff yt hi _).1 ((Points.le_preimage_iff _ _).2
        ((mem_nonzeroLocus_iff_basicOpen (s a) ((Points.le_preimage_iff _ _).1 hi)).1 ha))
    have e₃ := iSup_lattice e (evalSec y.1 y.2 h₁ ι hι) u hu (fun a => e₁ a ▸ Subtype.property _) e₂
      (valAt y.1 ((eqn Δ (below y.1) : Y.Fn) / r i))
    have e₄ (x : W.V) : valAt y.1 (ι x * (eqn Δ (below y.1) : Y.Fn)) =
        evalSec y.1 y.2 h₁ ι hι x * valAt y.1 ((eqn Δ (below y.1) : Y.Fn) / r i) := by
      rw [CartierDiv.mul_eqn_eq _ _ (r i)]
      exact SmallSec.valAt_mul (h₁.regularAt_iff.1 (Var.mem_riemannRochSpace_iff_regularAt_everywhere.1 (hι _) _)) h₃.regAt
    have e₅ : valAt y.1 (((eqn Δ (below y.1))⁻¹ ^ 1 * r i : Y.Fnˣ) : Y.Fn) =
        (valAt y.1 ((eqn Δ (below y.1) : Y.Fn) / r i))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      have e' : (((eqn Δ (below y.1))⁻¹ ^ 1 * r i : Y.Fnˣ) : Y.Fn) = ((eqn Δ (below y.1) : Y.Fn) / r i)⁻¹ := by
        rw [pow_one, Units.val_mul, Units.val_inv_eq_inv_val, inv_div, div_eq_inv_mul]
      rw [e', ← SmallSec.valAt_mul h₃.inv.regAt h₃.regAt, inv_mul_cancel₀ h₃.ne_zero, ← map_one (algebraMap F Y.Fn),
        valAt_const y.1 y.2, map_one]
    change ((1 : ℕ) : ℝ) * -Real.log (⨆ x : W.L, e.w (valAt y.1 (ι x * (eqn Δ (below y.1) : Y.Fn)))) =
      Real.log (e.w (valAt y.1 (((eqn Δ (below y.1))⁻¹ ^ 1 * r i : Y.Fnˣ) : Y.Fn))) - (1 : ℕ) * (1 : ℕ) * 0
    simp only [e₄]
    rw [e₃, e₅, map_inv₀, Real.log_inv]
    simp
end GlobalTheory.TrueGeo.OfLattice
