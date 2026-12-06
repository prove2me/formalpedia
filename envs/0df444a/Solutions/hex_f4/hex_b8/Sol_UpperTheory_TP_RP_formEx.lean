-- Prove2me | solution 1 for UpperTheory.TP.RP.formEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:54:09.108055+00:00
-- url     : https://prove2.me/submissions/0d90b26d-68d4-4e62-9131-33f679372b05

import Mathlib
import Definitions.hex_64.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ISupRangeWeightMapsEqTopDefiniteUnitary
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_6c.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsotypicOfJointlyInjectiveIntoIsotypic
import Definitions.hex_d8.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsMultilinearIntertwinerOfCommutingSubgroups
import Definitions.hex_21.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ArchimedeanUnitaryLeISupEmbUAndCommute
import Definitions.hex_ba.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_RightSub
import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_a6.hex_c8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_FormEx
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_c5.hex_5c.Thm_GlobalTheory_Branching_isIrreducible_smallRep_unitary
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_7d.hex_30.Thm_GlobalTheory_ClassFin_span_range_eq_top_of_isIrreducible
import Theorems.hex_cc.hex_a0.Thm_GlobalTheory_CompactDS_HasModel_add
import Theorems.hex_ec.hex_79.Thm_GlobalTheory_CuspMult_isIrreducible_comp_mulEquiv
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5d.hex_0e.Thm_GlobalTheory_DefU_AU_hasWt_mk
import Theorems.hex_26.hex_d6.Thm_GlobalTheory_DefU_embU_le_infU
import Theorems.hex_4a.hex_41.Thm_GlobalTheory_DefU_iSup_range_weight_eq_top
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_fe.hex_ac.Thm_GlobalTheory_EmbUnitary_exists_equiv_unitaryGroup
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_25.hex_00.Thm_GlobalTheory_IsSaturatedSubmodule_smul_mem_iff
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp
import Theorems.hex_db.hex_fd.Thm_GlobalTheory_ThK_Dbl_An_unfold
import Theorems.hex_0f.hex_df.Thm_GlobalTheory_UnitaryContainsType_restr_apply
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_24.hex_be.Thm_UpperTheory_archimedeanUnitary_le_iSup_embU_and_commute
import Theorems.hex_f8.hex_d2.Thm_UpperTheory_exists_multilinear_intertwiner_of_commuting_subgroups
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
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.DefU.AU.hasWt_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.UnitaryContainsType.restr_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


section
open scoped TensorProduct Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.RealLift UpperTheory.TP.RP
section
variable {I : Type} [Fintype I] {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)]
private theorem map_update_mem (S : Submodule ℂ (⨂[ℂ] i, V i)) (C : ∀ i, Set (Module.End ℂ (V i)))
    (hC : ∀ i, Submodule.span ℂ (C i) = ⊤)
    (hS : ∀ i, ∀ B ∈ C i, ∀ x ∈ S,
      PiTensorProduct.map (Function.update (fun i => (1 : Module.End ℂ (V i))) i B) x ∈ S)
    (i : I) (B : Module.End ℂ (V i)) :
    ∀ x ∈ S, PiTensorProduct.map (Function.update (fun i => (1 : Module.End ℂ (V i))) i B) x ∈ S := by
  have hB : B ∈ Submodule.span ℂ (C i) := hC i ▸ Submodule.mem_top
  induction hB using Submodule.span_induction with
  | mem B hB => exact hS i B hB
  | zero =>
    intro x _
    have h0 := (PiTensorProduct.mapMultilinear ℂ V V).map_update_zero (fun i => (1 : Module.End ℂ (V i))) i
    have h1 : PiTensorProduct.map (Function.update (fun i => (1 : Module.End ℂ (V i))) i 0) = 0 := h0
    rw [h1]
    exact S.zero_mem
  | add B D _ _ hB hD =>
    intro x hx
    rw [PiTensorProduct.map_update_add, LinearMap.add_apply]
    exact add_mem (hB x hx) (hD x hx)
  | smul c B _ hB =>
    intro x hx
    rw [PiTensorProduct.map_update_smul, LinearMap.smul_apply]
    exact S.smul_mem _ (hB x hx)
private theorem map_mem (S : Submodule ℂ (⨂[ℂ] i, V i))
    (hS : ∀ i (B : Module.End ℂ (V i)), ∀ x ∈ S,
      PiTensorProduct.map (Function.update (fun i => (1 : Module.End ℂ (V i))) i B) x ∈ S)
    (s : Finset I) : ∀ A : ∀ i, Module.End ℂ (V i), (∀ i, i ∉ s → A i = 1) → ∀ x ∈ S, PiTensorProduct.map A x ∈ S := by
  induction s using Finset.induction_on with
  | empty =>
    intro A hA x hx
    have : A = fun i => LinearMap.id := funext fun i => hA i (Finset.notMem_empty i)
    rw [this, PiTensorProduct.map_id]
    exact hx
  | insert a s ha ih =>
    intro A hA x hx
    have hsplit : A = fun i => (Function.update (fun i => (1 : Module.End ℂ (V i))) a (A a)) i ∘ₗ
        (Function.update A a 1) i := by
      funext i
      by_cases e : i = a
      · subst e
        simp only [Function.update_self]
        rfl
      · simp only [Function.update_of_ne e]
        rfl
    rw [hsplit, PiTensorProduct.map_comp, LinearMap.comp_apply]
    refine hS a _ _ (ih _ (fun i hi => ?_) x hx)
    by_cases e : i = a
    · subst e
      simp
    · rw [Function.update_of_ne e]
      exact hA i (by simp [e, hi])
private theorem exists_dual_ne (x : ⨂[ℂ] i, V i) (hx : x ≠ 0) :
    ∃ f : ∀ i, Module.Dual ℂ (V i), PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ f) x ≠ 0 := by
  by_contra hc
  push_neg at hc
  refine hx ((Module.forall_dual_apply_eq_zero_iff ℂ x).1 fun ℓ => ?_)
  obtain ⟨t, rfl⟩ := (PiTensorProduct.dualDistribEquiv (R := ℂ) (M := V)).surjective ℓ
  change PiTensorProduct.dualDistrib t x = 0
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c f => simp [hc f]
  | add a b ha hb => simp [ha, hb]
private theorem map_rank_one (f : ∀ i, Module.Dual ℂ (V i)) (v : ∀ i, V i) (x : ⨂[ℂ] i, V i) :
    PiTensorProduct.map (fun i => (f i).smulRight (v i)) x =
      PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ f) x • PiTensorProduct.tprod ℂ v := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c w =>
    simp only [map_smul, PiTensorProduct.map_tprod, PiTensorProduct.dualDistrib_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply]
    rw [MultilinearMap.map_smul_univ, smul_assoc]
  | add a b ha hb => simp only [map_add, ha, hb, LinearMap.add_apply, add_smul]
private theorem eq_top_of_closed (S : Submodule ℂ (⨂[ℂ] i, V i)) (hne : S ≠ ⊥)
    (hS : ∀ A : ∀ i, Module.End ℂ (V i), ∀ x ∈ S, PiTensorProduct.map A x ∈ S) : S = ⊤ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff S).1 hne
  obtain ⟨f, hf⟩ := exists_dual_ne x hx0
  refine top_le_iff.1 ?_
  rw [← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  have := hS (fun i => (f i).smulRight (v i)) x hx
  rw [map_rank_one] at this
  exact (S.smul_mem_iff hf).1 this
private theorem isIrreducible_of_factors {G : Type} [Group G] (ρ : Representation ℂ G (⨂[ℂ] i, V i))
    [Nontrivial (⨂[ℂ] i, V i)] (C : ∀ i, Set (Module.End ℂ (V i))) (hC : ∀ i, Submodule.span ℂ (C i) = ⊤)
    (h : ∀ i, ∀ B ∈ C i, ∃ g, ρ g = PiTensorProduct.map (Function.update (fun i => (1 : Module.End ℂ (V i))) i B)) :
    ρ.IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
  · exact bot_ne_top (congrArg Subrepresentation.toSubmodule e : (⊥ : Submodule ℂ (⨂[ℂ] i, V i)) = ⊤)
  by_cases hb : S.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective hb)
  · refine Or.inr (Subrepresentation.toSubmodule_injective (eq_top_of_closed _ hb fun A x hx => ?_))
    refine map_mem _ (map_update_mem _ C hC fun i B hB y hy => ?_) Finset.univ A
      (fun i hi => (hi (Finset.mem_univ i)).elim) x hx
    obtain ⟨g, hg⟩ := h i B hB
    rw [← hg]
    exact S.apply_mem_toSubmodule g hy
end
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
private theorem irr_on_emb (τ : E →+* ℂ) (lam : DomWeight n) :
    Representation.IsIrreducible ((GlobalTheory.Branching.sqRep ℂ n lam).comp
      ((GlobalTheory.UnitaryBC.cEmb τ).comp (GlobalTheory.UnitaryBC.embU n τ).subtype)) := by
  obtain ⟨e, he⟩ := GlobalTheory.EmbUnitary.exists_equiv_unitaryGroup E n τ
  have heq : (GlobalTheory.Branching.sqRep ℂ n lam).comp ((GlobalTheory.UnitaryBC.cEmb τ).comp (GlobalTheory.UnitaryBC.embU n τ).subtype) =
      (GlobalTheory.Branching.smallRep (GlobalTheory.Branching.unitaryIncl n) lam).comp e.toMulEquiv.toMonoidHom := by
    ext x : 1
    change GlobalTheory.Branching.sqRep ℂ n lam (GlobalTheory.UnitaryBC.cEmb τ (x : GlobalTheory.UnitaryBC.UA E n)) =
      GlobalTheory.Branching.sqRep ℂ n lam (GlobalTheory.Branching.unitaryIncl n (e x))
    rw [he]
  rw [heq]
  exact GlobalTheory.CuspMult.isIrreducible_comp_mulEquiv _ e.toMulEquiv (GlobalTheory.Branching.isIrreducible_smallRep_unitary n lam)
private theorem irr_atEmb (τ : E →+* ℂ) (lam : DomWeight n) : (atEmb τ lam).IsIrreducible :=
  GlobalTheory.CuspMult.isIrreducible_comp_mulEquiv _ (Subgroup.subgroupOfEquivOfLe (GlobalTheory.DefU.embU_le_infU τ)) (irr_on_emb τ lam)
private theorem comp_other {I : Type} {emb : I → (E →+* ℂ)}
    (hb : Function.Bijective (fun i => InfinitePlace.mk (emb i))) {i j : I} (e : j ≠ i)
    {y : GlobalTheory.UnitaryBC.UA E n} (hy : y ∈ GlobalTheory.UnitaryBC.embU n (emb i)) : GlobalTheory.UnitaryBC.cEmb (emb j) y = 1 := by
  have h4 := (Subgroup.mem_inf.1 hy).2
  rw [Subgroup.mem_iInf] at h4
  have h5 := h4 (emb j)
  rw [Subgroup.mem_iInf] at h5
  exact h5 fun e' => e (hb.1 e')
private theorem comps_eq_update {I : Type} {emb : I → (E →+* ℂ)} (lam : I → DomWeight n)
    (hb : Function.Bijective (fun i => InfinitePlace.mk (emb i))) {i : I}
    {y : GlobalTheory.UnitaryBC.UA E n} (hy : y ∈ GlobalTheory.UnitaryBC.embU n (emb i)) :
    (fun j => GlobalTheory.Branching.sqRep ℂ n (lam j) (GlobalTheory.UnitaryBC.cEmb (emb j) y)) =
      Function.update (fun j => (1 : Module.End ℂ (nablaSq ℂ n (lam j)))) i
        (GlobalTheory.Branching.sqRep ℂ n (lam i) (GlobalTheory.UnitaryBC.cEmb (emb i) y)) := by
  funext j
  by_cases e : j = i
  · subst e
    rw [Function.update_self]
  · rw [Function.update_of_ne e, comp_other hb e hy, map_one]
private theorem irr_tensRep {I : Type} [Fintype I] {emb : I → (E →+* ℂ)} (lam : I → DomWeight n)
    (hb : Function.Bijective (fun i => InfinitePlace.mk (emb i))) [Nontrivial (⨂[ℂ] i, nablaSq ℂ n (lam i))] :
    (tensRep emb lam).IsIrreducible := by
  refine isIrreducible_of_factors _ (fun i => Set.range (atEmb (emb i) (lam i)))
    (fun i => GlobalTheory.ClassFin.span_range_eq_top_of_isIrreducible _ _ _ (irr_atEmb _ _)) ?_
  rintro i _ ⟨g, rfl⟩
  refine ⟨g.1, ?_⟩
  exact congrArg PiTensorProduct.map (comps_eq_update lam hb (i := i) (y := g.1.1) g.2)
private theorem exists_equivariant {I : Type} [Fintype I] (emb : I → (E →+* ℂ))
    (hb : Function.Bijective (fun i => InfinitePlace.mk (emb i))) (lam : I → DomWeight n)
    (π : GlobalTheory.DefU.AutSub E n) (hw : ∀ i, GlobalTheory.UnitaryBC.HasWeightAt π.V (emb i) (lam i)) :
    ∃ μ : MultilinearMap ℂ (fun i => nablaSq ℂ n (lam i)) π.V, μ ≠ 0 ∧ ∀ x ∈ GlobalTheory.UnitaryBC.infU E n, ∀ v,
      π.rep x (μ v) = μ fun i => GlobalTheory.Branching.sqRep ℂ n (lam i) (GlobalTheory.UnitaryBC.cEmb (emb i) x) (v i) := by
  haveI : Nontrivial π.V := Submodule.nontrivial_iff_ne_bot.2 π.isAut.ne_bot
  obtain ⟨hgen, hcomm⟩ := UpperTheory.archimedeanUnitary_le_iSup_embU_and_commute E n
  obtain ⟨μ, hμ0, hμ⟩ := UpperTheory.exists_multilinear_intertwiner_of_commuting_subgroups (GlobalTheory.UnitaryBC.infU E n) I
    (fun i => (GlobalTheory.UnitaryBC.embU n (emb i)).subgroupOf (GlobalTheory.UnitaryBC.infU E n))
    (fun i j hij a ha b hb' => Subtype.ext (hcomm (emb i) (emb j) (fun e => hij (hb.1 e)) a.1 ha b.1 hb'))
    (fun i => nablaSq ℂ n (lam i)) (fun i => atEmb (emb i) (lam i)) (fun i => irr_atEmb _ _) π.V
    (π.rep.comp (GlobalTheory.UnitaryBC.infU E n).subtype) (fun i => by
      have h1 := GlobalTheory.DefU.iSup_range_weight_eq_top E n π (emb i) (lam i) (hw i)
      refine top_le_iff.1 (h1.ge.trans (iSup_le fun f => ?_))
      exact le_iSup_of_le ⟨f.toLinearMap, fun g v => LinearMap.congr_fun (f.isIntertwining' ⟨g.1.1, g.2⟩) v⟩ le_rfl)
  refine ⟨μ, hμ0, fun x hx => ?_⟩
  refine Subgroup.iSup_induction _ (C := fun x => ∀ v, π.rep x (μ v) =
      μ fun i => GlobalTheory.Branching.sqRep ℂ n (lam i) (GlobalTheory.UnitaryBC.cEmb (emb i) x) (v i)) (hgen hx) ?_ ?_ ?_
  · intro τ y hy v
    obtain ⟨i, hi⟩ := hb.2 (InfinitePlace.mk τ)
    have hi' : InfinitePlace.mk (emb i) = InfinitePlace.mk τ := hi
    have hy' : y ∈ GlobalTheory.UnitaryBC.embU n (emb i) := by
      unfold GlobalTheory.UnitaryBC.embU at hy ⊢
      rwa [hi']
    have hyI : y ∈ GlobalTheory.UnitaryBC.infU E n := GlobalTheory.DefU.embU_le_infU _ hy'
    have h2 := hμ i ⟨⟨y, hyI⟩, hy'⟩ v
    have h3 : (fun j => GlobalTheory.Branching.sqRep ℂ n (lam j) (GlobalTheory.UnitaryBC.cEmb (emb j) y) (v j)) =
        Function.update v i (atEmb (emb i) (lam i) ⟨⟨y, hyI⟩, hy'⟩ (v i)) := by
      funext j
      by_cases e : j = i
      · subst e
        rw [Function.update_self]
        rfl
      · rw [Function.update_of_ne e, comp_other hb e hy', map_one, Module.End.one_apply]
    rw [h3, h2]
    rfl
  · intro v
    simp only [map_one, Module.End.one_apply]
  · intro a b ha hb v
    rw [map_mul, Module.End.mul_apply, hb, ha]
    simp only [map_mul, Module.End.mul_apply]
end
end

set_option autoImplicit false
open scoped TensorProduct Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.RealLift UpperTheory.TP.RP
namespace UpperTheory.TP.RP
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (I : Type) [Fintype I] (emb : I → (E →+* ℂ)),
      Function.Bijective (fun i => InfinitePlace.mk (emb i)) → ∀ (lam : I → DomWeight n) (U : Submodule ℂ (GlobalTheory.UnitaryBC.UA E n → ℂ)),
      GlobalTheory.UnitaryBC.IsAutRepU U → (∀ i, GlobalTheory.UnitaryBC.HasWeightAt U (emb i) (lam i)) →
      ∃ (ρ : Representation ℂ (GlobalTheory.UnitaryBC.infU E n) (⨂[ℂ] i, nablaSq ℂ n (lam i))) (j : (⨂[ℂ] i, nablaSq ℂ n (lam i)) →ₗ[ℂ] (GlobalTheory.UnitaryBC.UA E n → ℂ)),
        FiniteDimensional ℂ (⨂[ℂ] i, nablaSq ℂ n (lam i)) ∧ ρ.IsIrreducible ∧
        (∀ k, ρ k = PiTensorProduct.map fun i => GlobalTheory.Branching.sqRep ℂ n (lam i) (GlobalTheory.UnitaryBC.cEmb (emb i) k.1)) ∧
        Function.Injective j ∧ (∀ x, j x ∈ U) ∧ ∀ k x, j (ρ k x) = GlobalTheory.UnitaryBC.RU E n k.1 (j x) := by
  intro E _ _ _ n hn I _ emb hb lam U hU hw
  let π : GlobalTheory.DefU.AutSub E n := ⟨U, hU⟩
  obtain ⟨μ, hμ0, hμ⟩ := exists_equivariant emb hb lam π hw
  have hl : PiTensorProduct.lift μ ≠ 0 := fun h => hμ0 (by
    ext v : 1
    have := LinearMap.congr_fun h (PiTensorProduct.tprod ℂ v)
    rw [PiTensorProduct.lift.tprod] at this
    simpa using this)
  haveI : Nontrivial (⨂[ℂ] i, nablaSq ℂ n (lam i)) := by
    by_contra hs
    rw [not_nontrivial_iff_subsingleton] at hs
    exact hl (LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero])
  have hirr := irr_tensRep (emb := emb) lam hb
  let j : (⨂[ℂ] i, nablaSq ℂ n (lam i)) →ₗ[ℂ] (GlobalTheory.UnitaryBC.UA E n → ℂ) :=
    π.V.subtype ∘ₗ PiTensorProduct.lift μ
  have hj : ∀ k x, j (tensRep emb lam k x) = GlobalTheory.UnitaryBC.RU E n k.1 (j x) := by
    intro k x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c v =>
      simp only [map_smul]
      congr 1
      change ((PiTensorProduct.lift μ) (PiTensorProduct.map _ (PiTensorProduct.tprod ℂ v))).1 =
        GlobalTheory.UnitaryBC.RU E n k.1 ((PiTensorProduct.lift μ) (PiTensorProduct.tprod ℂ v)).1
      rw [PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod, ← hμ k.1 k.2 v]
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  refine ⟨tensRep emb lam, j, inferInstance, hirr, fun _ => rfl, ?_, fun x => (PiTensorProduct.lift μ x).2, hj⟩
  let S : Subrepresentation (tensRep emb lam) :=
    ⟨LinearMap.ker j, fun k x hx => by
      have hx' : j x = 0 := hx
      change j _ = 0
      rw [hj, hx', map_zero]⟩
  rcases hirr.eq_bot_or_eq_top S with h | h
  · exact LinearMap.ker_eq_bot.1 (congrArg Subrepresentation.toSubmodule h)
  · exfalso
    refine hl (LinearMap.ext fun x => Subtype.ext ?_)
    have hx : x ∈ S.toSubmodule := by rw [h]; trivial
    exact hx
end UpperTheory.TP.RP
