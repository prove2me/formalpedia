-- Prove2me | solution 2 for GlobalTheory.HolDict.IntoCusp.isHolCusp_of_zCusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:08.535638+00:00
-- url     : https://prove2.me/submissions/cd5fb121-ebc0-459d-8649-0682996f8afe

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitary
import Definitions.hex_c9.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProductStatement
import Definitions.hex_e0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAdelicFormOfBoundedSectionStatement
import Definitions.hex_93.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosedStatement
import Definitions.hex_6e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransvectionSubgroupCocompactHaarFundamentalDomaStatement
import Definitions.hex_55.hex_fd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FjFlow
import Definitions.hex_ac.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CompactEntryBounds
import Definitions.hex_bb.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolomorphicCuspFormOfAdelicConstantTermsZero
import Theorems.hex_fd.hex_a9.Thm_GlobalTheory_HolDict_IntoCusp_const_mean_eq_zero
import Theorems.hex_91.hex_db.Thm_GlobalTheory_HolDict_IntoCusp_lact_flow
import Theorems.hex_8d.hex_cb.Thm_GlobalTheory_HolDict_IntoCusp_rmul_flow
import Theorems.hex_2f.hex_a5.Thm_GlobalTheory_HolDict_IntoCusp_lact_mem
import Theorems.hex_3f.hex_e3.Thm_GlobalTheory_HolDict_IntoCusp_bchar_ne
import Theorems.hex_44.hex_cc.Thm_GlobalTheory_HolDict_IntoCusp_inZe_iff
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_HolDict_IntoCusp_archM_mul
import Theorems.hex_0e.hex_4e.Thm_GlobalTheory_HolDict_IntoCusp_det_archM_conj
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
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
import Theorems.hex_3b.hex_6f.Thm_Formalism_L2_Pj_adel_muPin
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c2.hex_9b.Thm_GlobalTheory_HolDict_BackHol_archM_mul
import Theorems.hex_1a.hex_83.Thm_GlobalTheory_HolDict_FdDom_dom_iff_frDoms
import Theorems.hex_7e.hex_d7.Thm_GlobalTheory_HolDict_ModelRep_conj_mem
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_9f.hex_f1.Thm_GlobalTheory_PointAtPlace_archM_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_49.hex_ef.Thm_GlobalTheory_T_adelicTransvectionSubgroup_eq_adeles_closed
import Theorems.hex_b7.hex_8c.Thm_GlobalTheory_T_exists_archimedean_lift_unitaryGroupProduct
import Theorems.hex_ae.hex_2d.Thm_GlobalTheory_T_holomorphicAdelicForm_of_boundedSection
import Theorems.hex_37.hex_14.Thm_GlobalTheory_T_transvectionSubgroup_cocompact_haar_fundamentalDomain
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
import Theorems.hex_bb.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_det_flowMat
import Theorems.hex_36.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flowMat_eq
import Theorems.hex_1e.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flowMat_mul
import Theorems.hex_96.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flow_flow
import Theorems.hex_7f.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_FD_FundamentalDomainTranslate_fd_translate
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
import Theorems.hex_1d.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_flow_real_mem_dom
import Theorems.hex_aa.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_sec_periodic
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.IntoCusp
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs ReciprocityTheory.ChartRestriction.G.FD.TransvectionPeriodicity
set_option maxHeartbeats 1000000
namespace GlobalTheory.HolDict.IntoCusp
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (dict : GA D V → Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame (X k).Ψ r) (mu : GA D V → ℂ) (c : Comp → ℂ) (Kf : Subgroup (GA D V)), HolShape M → GoodDict θ M w hr X la dict mu c Kf → ∀ P : FDSec X, (∀ k, (X k).IsBddSec (la k) (P k)) → ZCusp V (adel V dict (muPin V dict mu c) P) → IsHolCusp X la P := by
  intro D θ V S M w r hr Comp X la dict mu c Kf hM hG P hP hZ k
  have hF := GlobalTheory.T.holomorphicAdelicForm_of_boundedSection D θ V S M w r hr Comp X la dict mu c Kf hM hG P hP
  obtain ⟨e, he, -, -⟩ := GlobalTheory.HolDict.FdDom.dom_iff_frDoms D θ V S M w r hr Comp X la dict mu c Kf hM hG k
  subst hr
  haveI : IsTopologicalGroup (GA D V) := by
    haveI : IsModuleTopology (AF D.host.F) (AF D.host.F ⊗[D.host.F] D.host.E) := ⟨rfl⟩
    haveI : IsTopologicalRing (AF D.host.F ⊗[D.host.F] D.host.E) := IsModuleTopology.isTopologicalRing (AF D.host.F) _
    exact inferInstanceAs (IsTopologicalGroup (HR (AF D.host.F) D.sp.cm.sig V.gram))
  refine ⟨hP k, fun ξ hξ x hx => ?_⟩
  set φ := adel V dict (muPin V dict mu c) P with hφ
  have hGm : (X k).Gm = -V.gramᵀ := (hG.model k).1
  obtain ⟨th, -, -, -, -, hdom, hsurj, -⟩ := hG.unif
  obtain ⟨g, γ₀, hγ₀, b, hb, hg⟩ := hsurj k x hx
  obtain ⟨γ, hγ, hfr, hu⟩ := hG.base.2.2 g
  have hy := hdom g
  unfold FrAt at hfr
  rw [hg] at hfr hu hy
  simp only at hfr hu hy
  set y := rmul (lact γ₀ x) b with hydef
  set η : Fin V.rank → D.host.E := (γ₀ : Matrix (Fin V.rank) (Fin V.rank) D.host.E) *ᵥ ξ with hη
  have hη0 : herm (X k).Gm η η = 0 := by rw [hη, ((X k).Γ_stab γ₀ hγ₀).1, hξ.2.1]
  have hiso : IsoVec V η := by
    refine ⟨fun h0 => hξ.2.2 ?_, ?_⟩
    · have : ((γ₀⁻¹ : GL (Fin V.rank) D.host.E) : Matrix (Fin V.rank) (Fin V.rank) D.host.E) *ᵥ η = ξ := by
        rw [hη, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      rw [← this, h0, Matrix.mulVec_zero]
    · rw [← neg_eq_zero, ← hη0, hGm]
      simp only [herm, dotProduct, mulVec, Matrix.neg_apply, transpose_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      have : (D.sp.cm.sig : D.host.E →+* D.host.E) (η a') = cc (η a') := rfl
      rw [this]
      ring
  have hZe : ∀ ρ (m : Mt V.rank), InZe (gramAt D V ρ) (fun i => tauE D ρ (η i)) m ↔
      ∃ s : ℝ, m = (X k).flowMat η (e ρ) s := by
    intro ρ m
    rw [← inZe_iff (X k) hGm η (e ρ) m, he ρ]
    rfl
  obtain ⟨L, hL1, -, hLc, hLm, hLi, -, -, hcomm, -⟩ := GlobalTheory.T.exists_archimedean_lift_unitaryGroupProduct D θ V hG.inf
  obtain ⟨-, -, hZa, hZb, -⟩ := GlobalTheory.T.adelicTransvectionSubgroup_eq_adeles_closed D θ V hG.inf η hiso
  obtain ⟨⟨μ, 𝓕, hμ, h𝓕, -⟩, hfin, hdec⟩ := GlobalTheory.T.transvectionSubgroup_cocompact_haar_fundamentalDomain D θ V hG.inf η hiso
  obtain ⟨ex, hex, -⟩ := hG.wt
  set f : ((X k).Ψ → ℝ) → ℂ := fun s => P k ((X k).flow ξ (fun τ => (s τ : ℂ)) x) with hf
  set C₀ : ℂ := c k * mu g * bchar (la k) b with hC₀
  have hC₀ne : C₀ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (hG.cNe k) ?_) (bchar_ne (X k) (la k) hb)
    rw [← norm_ne_zero_iff, hG.muUnit.2.1 g]
    exact one_ne_zero

  have key : ∀ (s : (X k).Ψ → ℝ), ∀ v ∈ GinfC V, (∀ ρ, archM V (θ ρ) v = (X k).flowMat η (e ρ) (s (e ρ))) →
      φ (v * (γ * g)) = C₀ * f s := by
    intro s v hv hvs
    have hu' : (γ * g)⁻¹ * v * (γ * g) ∈ GinfC V := by
      have := (MonoidHom.normal_ker (finHom V)).conj_mem v hv (γ * g)⁻¹
      rwa [inv_inv] at this
    obtain ⟨γ', hγ', x', hd, hx'⟩ := hu _ hu'
    have e1 : v * (γ * g) = γ * (g * ((γ * g)⁻¹ * v * (γ * g))) := by group
    have e2 : γ * g * ((γ * g)⁻¹ * v * (γ * g)) = v * (γ * g) := by group
    have e3 : x' = (X k).flow η (fun τ => (s τ : ℂ)) y := by
      funext τ
      obtain ⟨ρ, rfl⟩ := e.surjective τ
      have h1 := hx' ρ (e ρ) (he ρ)
      have h2 := hfr ρ (e ρ) (he ρ)
      rw [e2, archM_mul, hvs] at h1
      show mat x' (e ρ) = (X k).flowMat η (e ρ) (s (e ρ)) * mat y (e ρ)
      rw [h1, h2, Matrix.mul_assoc]
      rfl
    have e4 : mu ((γ * g)⁻¹ * v * (γ * g)) = 1 := by
      rw [hex _ hu']
      refine Finset.prod_eq_one fun ρ _ => ?_
      rw [det_archM_conj, hvs, det_flowMat _ hη0, _root_.one_zpow]
    have hxs : (X k).flow ξ (fun τ => (s τ : ℂ)) x ∈ (X k).dom := flow_real_mem_dom (X k) hξ.2.1 s x hx
    have hys : (X k).flow η (fun τ => (s τ : ℂ)) y ∈ (X k).dom := flow_real_mem_dom (X k) hη0 s y hy
    rw [e1, hF.aut.left γ hγ, hφ, adel_muPin, hd, hG.muUnit.1, e4, e3]
    simp only
    rw [(hP k).1.2.2 γ' hγ' _ hys, hG.chi k γ' hγ', hydef, ← rmul_flow, hη, ← lact_flow (X k) hγ₀,
      (hP k).1.2.1 _ (lact_mem (X k) hγ₀ hxs) b hb, (hP k).1.2.2 γ₀ hγ₀ _ hxs, hG.chi k γ₀ hγ₀, hC₀, hf]
    ring

  set m : ((X k).Ψ → ℝ) → D.what₂.Tau → Mt V.rank := fun s ρ => (X k).flowMat η (e ρ) (s (e ρ)) with hm
  have hmU : ∀ s, m s ∈ UG (gramAt D V) := by
    intro s
    obtain ⟨z, -, -, hz⟩ := hZb (m s) fun ρ => (hZe ρ _).2 ⟨_, rfl⟩
    have := hLm z
    rwa [funext hz] at this
  have hmc : Continuous m := by
    refine continuous_pi fun ρ => ?_
    simp only [hm, flowMat_eq]
    fun_prop
  have hιc : Continuous fun s => L (m s) := hLc.comp_continuous hmc hmU

  obtain ⟨U₀, hU₀, hlev⟩ := hF.aut.level
  let U : Subgroup (GA D V) := U₀.comap (MulAut.conj (γ * g)⁻¹).toMonoidHom
  have hUo : IsOpen (U : Set (GA D V)) := by
    have : Continuous fun a : GA D V => (γ * g)⁻¹ * a * (γ * g)⁻¹⁻¹ := (continuous_const.mul continuous_id).mul continuous_const
    exact hU₀.preimage this
  have hval : ∀ z ∈ ZI V η, ∃ t : (X k).Ψ → ℝ, ∀ s, φ (z * (L (m s) * (γ * g))) = C₀ * f (t + s) := by
    intro z hz
    obtain ⟨q, -, hq, u, huZ, huI, a, -, haF, haU, rfl⟩ := hdec U hUo z hz
    choose t ht using fun ρ => (hZe ρ _).1 (hZa u huZ ρ)
    refine ⟨fun τ => t (e.symm τ), fun s => ?_⟩
    obtain ⟨hI, hA⟩ := hL1 _ (hmU s)
    have e1 : q * u * a * (L (m s) * (γ * g)) = q * ((u * L (m s) * (γ * g)) * ((γ * g)⁻¹ * a * (γ * g)⁻¹⁻¹)) := by
      rw [mul_assoc (q * u) a, ← mul_assoc a, hcomm a haF _ hI]
      group
    rw [e1, hF.aut.left q hq, hlev ((γ * g)⁻¹ * a * (γ * g)⁻¹⁻¹) haU ((MonoidHom.normal_ker (infHom V)).conj_mem a haF _)]
    refine key _ _ (mul_mem huI hI) fun ρ => ?_
    rw [archM_mul, hA, ht, hm]
    simp only
    rw [flowMat_mul _ hη0]
    simp
  have hper : ∀ p ∈ (X k).periods (la k), ∀ s, f (p + s) = f s := by
    intro p hp s
    have h1 : (X k).flow ξ (fun τ => ((p + s) τ : ℂ)) x =
        (X k).flow ξ (fun τ => (p τ : ℂ)) ((X k).flow ξ (fun τ => (s τ : ℂ)) x) := by
      rw [flow_flow (X k) hξ.2.1]
      congr 1
      funext τ
      simp
    simp only [hf]
    rw [h1]
    exact sec_periodic (X k) (la k) (P k) (hP k).1 hξ.1 hξ.2.1 hp _ (flow_real_mem_dom (X k) hξ.2.1 s x hx)
  unfold Data.fj
  split_ifs with h1 h2
  swap
  · rfl
  swap
  · rfl
  obtain ⟨-, hD, -, hDf⟩ := h2.choose_spec
  obtain ⟨hμ0, hμt⟩ := hfin μ 𝓕 hμ h𝓕
  obtain ⟨C, hC⟩ := hF.bdd
  haveI : BorelSpace (GA D V) := ⟨rfl⟩
  haveI : IsFiniteMeasure (μ.restrict 𝓕) := ⟨by rw [Measure.restrict_apply_univ]; exact hμt.lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict h2.choose) := ⟨by rw [Measure.restrict_apply_univ]; exact hDf⟩
  have h0 : C₀ * ∫ s in h2.choose, f s = 0 := by
    refine const_mean_eq_zero (volume.restrict h2.choose) (μ.restrict 𝓕) (by rwa [Measure.restrict_apply_univ])
      (fun s z => φ ((z : GA D V) * (L (m s) * (γ * g)))) ?_ C (fun _ _ => hC _) (fun s => hZ η hiso μ 𝓕 hμ h𝓕 _) _ ?_
    · exact hF.aut.cont.comp ((continuous_subtype_val.comp continuous_snd).mul
        ((hιc.comp continuous_fst).mul continuous_const))
    · intro z
      obtain ⟨t, ht⟩ := hval z z.2
      simp only [ht]
      rw [integral_const_mul, FundamentalDomainTranslate.fd_translate _ _ hD f hper t]
  have h3 := (mul_eq_zero.1 h0).resolve_left hC₀ne
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero, Complex.exp_zero, mul_one]
  exact mul_eq_zero_of_right _ h3
end GlobalTheory.HolDict.IntoCusp
