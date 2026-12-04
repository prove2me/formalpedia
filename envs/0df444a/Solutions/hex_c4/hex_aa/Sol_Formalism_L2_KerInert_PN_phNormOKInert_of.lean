-- Prove2me | solution 1 for Formalism.L2.KerInert.PN.phNormOKInert_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:29:46.313871+00:00
-- url     : https://prove2.me/submissions/6b63b940-614c-41e5-8352-a1bc2ba15b85

import Definitions.hex_30.hex_f5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_EndInt
import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_33.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PhNorm
import Theorems.hex_d0.hex_a6.Thm_P2M_Formalism_L2_KerInert_PN_g_change__647c3f92021b
import Theorems.hex_4b.hex_54.Thm_Formalism_L2_KerInert_PN_phNormAt_varChange
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_74.hex_d7.Thm_Formalism_HC_D7_q4
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_4b.hex_4f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_finrank_K
import Theorems.hex_ee.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_sqrt_sq
import Theorems.hex_4a.hex_61.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_brcc_delta_ne
import Theorems.hex_b7.hex_07.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_covA_span
import Theorems.hex_80.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_discriminant_mod_four
import Theorems.hex_96.hex_4c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_g2_g3_eq_periodPair
import Theorems.hex_1f.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_emb_conj
import Theorems.hex_ea.hex_ca.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_emb_conj
import Theorems.hex_1b.hex_aa.Thm_Formalism_L2_KerInert_Dict_expMv_eq_mvExp
import Theorems.hex_d8.hex_cf.Thm_Formalism_L2_KerInert_Dict_formal_phase_agree
import Theorems.hex_1d.hex_9c.Thm_Formalism_L2_KerInert_IwahoriBlocks_mulBy_g
import Theorems.hex_81.hex_e5.Thm_Formalism_L2_KerInert_IwahoriBlocks_norm_two_three
import Theorems.hex_ad.hex_5d.Thm_Formalism_L2_KerInert_IwahoriBlocks_vc_params
import Theorems.hex_73.hex_5f.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_disc_curve
import Theorems.hex_b4.hex_9b.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_hasCMBy_curve
import Theorems.hex_f3.hex_e9.Thm_Formalism_L2_KerInert_Sigma_inv_good
import Theorems.hex_cb.hex_3e.Thm_Formalism_L2_KerInert_Sigma_lamC_coe
import Theorems.hex_36.hex_7a.Thm_Formalism_L2_KerInert_Sigma_secondEisensteinAlgebraic
import Theorems.hex_44.hex_d2.Thm_Formalism_L2_KerInert_Sigma_sgSer_eq
import Theorems.hex_ff.hex_3d.Thm_Formalism_L2_KerInert_Sigma_wModel_g
import Theorems.hex_dd.hex_f4.Thm_Formalism_L2_KerInert_Sigma_wpReg_eq
import Theorems.hex_d8.hex_60.Thm_Formalism_L2_KerInert_lamCIota
import Theorems.hex_57.hex_c2.Thm_Formalism_L2_KerInert_lamExt
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_68.hex_76.Thm_Formalism_L2_Th1_B_KKer_coe_eq_algebraMap
import Theorems.hex_fb.hex_05.Thm_Formalism_L2_Th1_B_KNorm_n3
import Theorems.hex_9b.hex_c0.Thm_Formalism_L2_Th1_B_KNorm_t4
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_88.hex_a3.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_wpReg_eq
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_f1.hex_fc.Thm_Formalism_L2_Th1_F2_lamOfLat
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_27.hex_7d.Thm_Formalism_L2_Th1_F_seriesScale
import Theorems.hex_d8.hex_fc.Thm_Formalism_L2_Th1_F_sigmaScale
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_0e.hex_5e.Thm_Formalism_L2_Th1_Top_calcP
import Theorems.hex_ea.hex_c8.Thm_Formalism_MainNotions_Ext_test_vector_mem_schwartz_bruhat
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_90.hex_7f.Thm_P2M_Formalism_L2_KerInert_Sigma_invAlg__f87bc909e53a
import Theorems.hex_00.hex_8e.Thm_PI_RayBoundIQW_HData_le
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans
import Theorems.hex_47.hex_a0.Thm_ReciprocityTheory_ChartRestriction_L1_omegaK_quad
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
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PN
open Formalism.L2.KerInert.VC
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric NumberField Formalism.L2.KerInert.IwahoriBlocks
namespace Formalism.L2.KerInert.PN
theorem _root_.solution : Formalism.L2.KerInert.PhNormOKInert := by
  intro D p _ cc δ g hAt h5 hIn hOW a _hcop
  obtain ⟨hcurve, -, hδ12, hLam, hOk⟩ := hAt
  have hcc : cc ≠ ⊥ := hcurve.1
  have hδ : δ ≠ 0 := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.brcc_delta_ne D cc hcurve δ hδ12
  obtain ⟨⟨L, hL⟩, -⟩ := Formalism.L2.Th1.F2.lamOfLat D cc δ hcc hδ
  have hLg : g.abelian₂ = L.lattice.toAddSubgroup := hLam.trans hL.symm
  obtain ⟨hg2, hg3⟩ := Formalism.L2.KerInert.Sigma.invAlg' D cc δ hcurve hδ12 L hL
  have hs2 := Formalism.L2.KerInert.Sigma.secondEisensteinAlgebraic D cc δ hcurve hδ12 L hL
  set a2 : Qbar := ⟨L.g₂, hg2⟩ with ha2
  set a3 : Qbar := ⟨L.g₃, hg3⟩ with ha3
  set s0 : Qbar := ⟨Formalism.L2.Th1.F.s2 L, hs2⟩ with hs0
  obtain ⟨e2, e3⟩ := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.g2_g3_eq_periodPair _ L (congrArg (fun A : AddSubgroup ℂ => (A : Set ℂ)) hLg.symm)
  have hd4 : D.host.d % 4 = 3 := by have := D.host.hyp.2.2.2.1; omega
  have hcmby := Formalism.L2.KerInert.Sigma.ChartWirtingerDerivatives.hasCMBy_curve D cc δ hcurve hδ12 L hL
  have hdisc := Formalism.L2.KerInert.Sigma.ChartWirtingerDerivatives.disc_curve D cc δ hcurve hδ12 L hL
  obtain ⟨ι, hι⟩ := Formalism.L2.KerInert.lamExt p g.lam
  have hιg2 : ι L.g₂ = g.lam a2 := hι a2
  have hιg3 : ι L.g₃ = g.lam a3 := hι a3
  have hιs : ι (Formalism.L2.Th1.F.s2 L) = g.lam s0 := hι s0
  have hwm : wModel g.lam g.abelian₂ = Formalism.L2.Th1.A.shortW (ι L.g₂) (ι L.g₃) := by
    have e4 : lamC g.lam (-(g2 g.abelian₂) / 4) = -(g.lam a2) / 4 := by
      have : -(g2 g.abelian₂) / 4 = ((-a2 / 4 : Qbar) : ℂ) := by rw [e2]; push_cast; rfl
      rw [this, Formalism.L2.KerInert.Sigma.lamC_coe, map_div₀, map_neg, map_ofNat]
    have e6 : lamC g.lam (-(g3 g.abelian₂) / 4) = -(g.lam a3) / 4 := by
      have : -(g3 g.abelian₂) / 4 = ((-a3 / 4 : Qbar) : ℂ) := by rw [e3]; push_cast; rfl
      rw [this, Formalism.L2.KerInert.Sigma.lamC_coe, map_div₀, map_neg, map_ofNat]
    rw [hιg2, hιg3]
    ext <;> simp [wModel, Formalism.L2.Th1.A.shortW, e4, e6]
  set W0 : WeierstrassCurve ℂ_[p] := Formalism.L2.Th1.A.shortW (ι L.g₂) (ι L.g₃) with hW0
  have hgW : g.W = g.C • W0 := by rw [G1.W, hwm]
  set ε : ℂ_[p] := ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) with hε

  have hΔ0 : W0.Δ = 1 := by
    have e : W0.Δ = ι L.g₂ ^ 3 - 27 * ι L.g₃ ^ 2 := by
      simp only [hW0, Formalism.L2.Th1.A.shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [e, ← map_pow, ← map_pow, ← map_ofNat ι 27, ← map_mul, ← map_sub, hdisc, map_one]
  obtain ⟨i1, i2, i3, i4, i6, hΔ⟩ := hOk.1
  obtain ⟨w1, w2, w3, w4, w6⟩ := hOW
  obtain ⟨k2, k3, n2, n3, nd⟩ := Formalism.L2.KerInert.Sigma.inv_good g.W h5 i1 i2 i3 i4 i6 hΔ w1 w2 w3 w4 w6
  have j1 : ‖(g.C • W0).a₁‖ ≤ 1 := by rw [← hgW]; exact i1
  have j2 : ‖(g.C • W0).a₂‖ ≤ 1 := by rw [← hgW]; exact i2
  have j3 : ‖(g.C • W0).a₃‖ ≤ 1 := by rw [← hgW]; exact i3
  have jΔ : ‖(g.C • W0).Δ‖ = 1 := by rw [← hgW]; exact hΔ
  obtain ⟨hu, hui, hr, hs, ht⟩ := vc_params h5 W0 rfl rfl rfl (by rw [hΔ0, norm_one]) g.C j1 j2 j3 jΔ
  have hW0' := Formalism.L2.KerInert.Sigma.wModel_g g.lam g.abelian₂ a2 a3 e2 e3
  rw [hwm] at hW0'
  obtain ⟨c2, c3⟩ := g_change' W0 g.C
  rw [← hgW, hW0'.1] at c2
  rw [← hgW, hW0'.2] at c3
  obtain ⟨t2, -⟩ := norm_two_three (p := p) h5
  have t4 : ‖(4 : ℂ_[p])‖ = 1 := by
    rw [show (4 : ℂ_[p]) = 2 * 2 by norm_num, norm_mul, t2, one_mul]
  have m2 : ‖ι L.g₂‖ ≤ 1 := by
    rw [c2, norm_mul, norm_pow, hui, one_pow, one_mul, ← hιg2] at n2; exact n2
  have m3 : ‖ι L.g₃‖ ≤ 1 := by
    rw [c3, norm_mul, norm_pow, hui, one_pow, one_mul, ← hιg3] at n3; exact n3
  have hIC : Formalism.L2.Th1.E.IntCurve (Formalism.L2.Th1.E.curveL p L ι) := by
    refine ⟨by simp [Formalism.L2.Th1.E.curveL, Formalism.L2.Th1.A.shortW], by simp [Formalism.L2.Th1.E.curveL, Formalism.L2.Th1.A.shortW],
      by simp [Formalism.L2.Th1.E.curveL, Formalism.L2.Th1.A.shortW], ?_, ?_, ?_⟩
    · show ‖-(ι L.g₂) / 4‖ ≤ 1
      rw [norm_div, norm_neg, t4, div_one]; exact m2
    · show ‖-(ι L.g₃) / 4‖ ≤ 1
      rw [norm_div, norm_neg, t4, div_one]; exact m3
    · show ‖W0.Δ‖ = 1
      rw [hΔ0, norm_one]
  have hcoef0 : Formalism.L2.Th1.C.CoeffIn (RB p) W0 := by
    obtain ⟨q1, q2, q3, q4, q6, -⟩ := hIC
    exact ⟨q1, q2, q3, q4, q6⟩

  obtain ⟨ωK, hω, hspan⟩ := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.covA_span D.host.K D.host.d (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.discriminant_mod_four D)
    ⟨D.host.sqrtMinusD, Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_sqrt_mem D⟩ (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_sqrt_sq D)
    (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_finrank_K D)
  set xs : D.host.K := ⟨D.host.sqrtMinusD, Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_sqrt_mem D⟩ with hxs
  have hx2 : (D.host.φ₀ (xs : D.host.E)) ^ 2 = -(D.host.d : ℂ) := by
    have h := congrArg (fun y : D.host.K => D.host.φ₀ (y : D.host.E)) (Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_sqrt_sq D)
    rw [← hxs] at h
    push_cast at h
    rw [map_pow] at h
    rw [h, map_neg, map_natCast]
  set ω := Formalism.L2.Th1.CM.omegaK D.host.d with hωdef
  have hom : (2 * ω - 1) ^ 2 = -(D.host.d : ℂ) := by
    rw [hωdef]; unfold Formalism.L2.Th1.CM.omegaK
    have hsq : ((Real.sqrt D.host.d : ℝ) : ℂ) ^ 2 = (D.host.d : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
    linear_combination (-1 : ℂ) * hsq + (((Real.sqrt D.host.d : ℝ) : ℂ) ^ 2) * Complex.I_sq
  have hconjω : starRingEnd ℂ ω = 1 - ω := by
    rw [hωdef]; unfold Formalism.L2.Th1.CM.omegaK
    simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  have h2E : ((2 : D.host.K) : D.host.E) = 2 := by
    rw [show (2 : D.host.K) = 1 + 1 by norm_num]; push_cast; norm_num
  have hωφ : D.host.φ₀ ((ωK : D.host.K) : D.host.E) = (1 + D.host.φ₀ (xs : D.host.E)) / 2 := by
    rw [hω]; push_cast; simp only [map_div₀, map_add, map_one]; rw [h2E, map_ofNat]
  have hc : ∀ k : ℤ, ((k : 𝓞 D.host.K) : D.host.K) = (k : D.host.K) := fun k => by
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_intCast]
  obtain ⟨m, n, rfl⟩ := hspan a
  have ea : (((m : 𝓞 D.host.K) + (n : 𝓞 D.host.K) * ωK : 𝓞 D.host.K) : D.host.K) =
      (m : D.host.K) + (n : D.host.K) * (ωK : D.host.K) := by
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast, map_intCast,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap]
  set z : ℂ := D.host.φ₀ ((((m : 𝓞 D.host.K) + (n : 𝓞 D.host.K) * ωK : 𝓞 D.host.K) : D.host.K) : D.host.E) with hz
  have hzv : z = (m : ℂ) + (n : ℂ) * D.host.φ₀ ((ωK : D.host.K) : D.host.E) := by
    rw [hz, ea]; push_cast; simp only [map_add, map_mul, map_intCast]
  have hzb : D.host.φ₀ (D.host.conj ((((m : 𝓞 D.host.K) + (n : 𝓞 D.host.K) * ωK : 𝓞 D.host.K) : D.host.K) : D.host.E)) =
      starRingEnd ℂ z := Formalism.BasicNotions.Examples₂.emb_conj D.host D.host.φ₀ _
  have hpair : ∃ m' n' : ℤ, z = (m' : ℂ) + (n' : ℂ) * ω ∧ starRingEnd ℂ z = (m' : ℂ) + (n' : ℂ) * (1 - ω) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hx2.trans hom.symm) with h | h
    · have e : D.host.φ₀ ((ωK : D.host.K) : D.host.E) = ω := by rw [hωφ, h]; ring
      refine ⟨m, n, by rw [hzv, e], ?_⟩
      rw [hzv, e, map_add, map_mul, map_intCast, map_intCast, hconjω]
    · have e : D.host.φ₀ ((ωK : D.host.K) : D.host.E) = 1 - ω := by rw [hωφ, h]; ring
      refine ⟨m + n, -n, by rw [hzv, e]; push_cast; ring, ?_⟩
      rw [hzv, e, map_add, map_mul, map_intCast, map_intCast, map_sub, map_one, hconjω]; push_cast; ring
  obtain ⟨m', n', hz1, hz2⟩ := hpair
  have hcτ : tauK D g.lam ((((m : 𝓞 D.host.K) + (n : 𝓞 D.host.K) * ωK : 𝓞 D.host.K) : D.host.K)) = ι z :=
    (Formalism.L2.KerInert.lamCIota p g.lam ι hι).1 _ (Formalism.MainNotions.Ext.test_vector_mem_schwartz_bruhat D _)
  have hcbτ : tauKc D g.lam ((((m : 𝓞 D.host.K) + (n : 𝓞 D.host.K) * ωK : 𝓞 D.host.K) : D.host.K)) =
      ι (starRingEnd ℂ z) := by
    unfold tauKc
    rw [← hzb]
    exact (Formalism.L2.KerInert.lamCIota p g.lam ι hι).1 _ (Formalism.MainNotions.Ext.test_vector_mem_schwartz_bruhat D _)
  rw [hcτ, hcbτ]
  set k : ℕ := (D.host.d + 1) / 4 with hk
  have hq := ReciprocityTheory.ChartRestriction.L1.omegaK_quad D.host.d hd4
  have hN : ι z * ι (starRingEnd ℂ z) = (((m' ^ 2 + m' * n' + n' ^ 2 * (k : ℤ) : ℤ)) : ℂ_[p]) := by
    rw [← map_mul, hz2, hz1, ← map_intCast ι]
    congr 1
    push_cast
    linear_combination (-(n' : ℂ) ^ 2) * hq
  have hmem : (ι z, ι (starRingEnd ℂ z)) ∈ Formalism.L2.Th1.Top.pairsK D.host.d p ι := by
    refine subset_closure ⟨(m', n'), ?_⟩
    show (ι ((m' : ℂ) + (n' : ℂ) * ω), ι ((m' : ℂ) + (n' : ℂ) * (1 - ω))) = (ι z, ι (starRingEnd ℂ z))
    rw [hz2, hz1]
  obtain ⟨-, -, hpairs, -⟩ := Formalism.L2.Th1.Top.calcP D.host.d L hd4 hcmby p h5 ι hIC
  obtain ⟨hE0, hPN0, -⟩ := hpairs _ _ hmem
  have hT := phNormAt_varChange W0 hcoef0 g.C hu.le hui.le hr hs ht (ι (Formalism.L2.Th1.F.s2 L)) _ _ _ hN hE0 hPN0
  rw [← hgW] at hT

  have hser : sgSer g.lam g.abelian₂ = Formalism.L2.Th1.B.sgStar (g.lam s0) (Formalism.L2.Th1.F.pOf (g.lam a2) (g.lam a3)) := by
    rw [hLg]; exact Formalism.L2.KerInert.Sigma.sgSer_eq g.lam L a2 a3 s0 rfl rfl rfl
  have hwp : Formalism.L2.Th1.A.wpReg g.W =
      PowerSeries.C (ε ^ 2) * PowerSeries.rescale ε (Formalism.L2.Th1.F.pOf (g.lam a2) (g.lam a3)) := by
    rw [Formalism.L2.KerInert.Sigma.wpReg_eq, c2, c3]
    exact (Formalism.L2.Th1.F.seriesScale ℂ_[p] (g.lam a2) (g.lam a3) ε).2.2.2.1
  have hR : PowerSeries.rescale ε (sgSer g.lam g.abelian₂) =
      PowerSeries.C ε * Formalism.L2.Th1.B.sgW g.W (ε ^ 2 * ι (Formalism.L2.Th1.F.s2 L)) := by
    unfold Formalism.L2.Th1.B.sgW
    rw [hser, hwp, hιs]
    exact ((Formalism.L2.Th1.F.sigmaScale ℂ_[p] (Formalism.L2.Th1.F.pOf (g.lam a2) (g.lam a3)) (g.lam s0) ε).2).symm
  have hph : g.ph = Formalism.L2.Th1.B.phW g.W (ε ^ 2 * ι (Formalism.L2.Th1.F.s2 L)) :=
    Formalism.L2.KerInert.Dict.formal_phase_agree p g _ hOk hR

  have hX : (g.phAt (Xv ()) : MvPowerSeries Unit ℂ_[p]) = g.ph := PowerSeries.X_subst g.ph
  have hM : (g.phAt (g.mulBy (ι z) (Xv ())) : MvPowerSeries Unit ℂ_[p]) =
      PowerSeries.subst (Formalism.L2.Th1.C.mulBy (Formalism.L2.Th1.A.logSer g.W) (Formalism.L2.Th1.A.expSer g.W) (ι z)) g.ph := by
    unfold G1.phAt; rw [mulBy_g g hOk]
  rw [hM, hX, hph]
  have hsm : (MvPowerSeries.C (ι z * ι (starRingEnd ℂ z)) *
      Formalism.L2.Th1.B.phW g.W (ε ^ 2 * ι (Formalism.L2.Th1.F.s2 L)) : MvPowerSeries Unit ℂ_[p]) =
      ((ι z * ι (starRingEnd ℂ z)) • Formalism.L2.Th1.B.phW g.W (ε ^ 2 * ι (Formalism.L2.Th1.F.s2 L)) : ℂ_[p]⟦X⟧) := by
    rw [PowerSeries.smul_eq_C_mul]; rfl
  rw [hsm]
  obtain ⟨h0, h1⟩ := hT
  refine ⟨h0, ?_⟩
  rw [Formalism.L2.KerInert.Dict.expMv_eq_mvExp h0]
  intro e
  exact h1 e
end Formalism.L2.KerInert.PN
