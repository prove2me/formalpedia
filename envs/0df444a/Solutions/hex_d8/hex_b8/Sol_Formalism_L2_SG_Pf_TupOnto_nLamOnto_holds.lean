-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupOnto.nLamOnto_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:13:54.646528+00:00
-- url     : https://prove2.me/submissions/8cb02202-6603-4d8e-a7c8-fca9c29b1dd9

import Mathlib
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_32.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOnto
import Theorems.hex_05.hex_33.Thm_Formalism_L2_SG_Pf_TupOnto_levi_exists
import Theorems.hex_9f.hex_f5.Thm_Formalism_L2_SG_Pf_TupOnto_eich_exists
import Theorems.hex_88.hex_78.Thm_Formalism_L2_SG_Pf_TupOnto_levi_keeps
import Theorems.hex_2d.hex_a7.Thm_Formalism_L2_SG_Pf_TupOnto_hT_aE_left
import Theorems.hex_0b.hex_0e.Thm_Formalism_L2_SG_Pf_TupOnto_hT_aE_right
import Theorems.hex_02.hex_b7.Thm_Formalism_L2_SG_Pf_TupOnto_sE_herm
import Theorems.hex_7d.hex_59.Thm_Formalism_L2_SG_Pf_TupOnto_nilF_orth
import Theorems.hex_9d.hex_38.Thm_Formalism_L2_SG_Pf_TupOnto_eich_keeps
import Theorems.hex_0a.hex_ca.Thm_Formalism_L2_SG_Pf_TupOnto_exists_eigenvalueGLOne_eq_cuspidalLabel_gen
import Theorems.hex_e5.hex_9f.Thm_Formalism_L2_SG_Pf_TupOnto_aaF_cs
import Theorems.hex_84.hex_a6.Thm_Formalism_L2_SG_Pf_TupOnto_aaF_last
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_07.hex_47.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_clear
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e5.hex_b2.Thm_Formalism_HermitianLatticeCounting_P_S4aux_orth_span
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_d1.hex_f5.Thm_Formalism_L2_SG_Closed_IsSplitRow_holds
import Theorems.hex_ab.hex_e0.Thm_Formalism_L2_SG_Pf_frame_castSucc_td
import Theorems.hex_c4.hex_de.Thm_Formalism_L2_SG_Pf_frame_last_td
import Theorems.hex_d5.hex_1b.Thm_Formalism_L2_SG_Pf_mem_orth_iff
import Theorems.hex_8d.hex_76.Thm_Formalism_L2_SG_Pf_mem_orth_iff_td
import Theorems.hex_b2.hex_49.Thm_Formalism_L2_SG_Pf_nlamPf_mul
import Theorems.hex_56.hex_79.Thm_Formalism_L2_S_Pv_ClassCounting_orth_span
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_e0.hex_c6.Thm_Formalism_MainNotions_InterlacingSignCuts_IsPolyG_add
import Theorems.hex_82.hex_76.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_add
import Theorems.hex_23.hex_d2.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_smul
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9e.hex_45.Thm_Formalism_MainNotions_mem_orth_iff
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_93.hex_a3.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_e_mem_X
import Theorems.hex_1d.hex_24.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_mem_orth_iff
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_b7.hex_06.Thm_PI_NRCW_e_mem_X
import Theorems.hex_a9.hex_98.Thm_PI_SRW_mem_orth_iff
import Theorems.hex_d9.hex_d7.Thm_PI_SRW_pair_int
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_eb.hex_34.Thm_PI_TermsAtPtFiniteW_HeisW_nil_e
import Theorems.hex_13.hex_e0.Thm_PI_TermsAtPtFiniteW_LeviW_gmap_of_isom
import Theorems.hex_1c.hex_40.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_e_mem_X
import Theorems.hex_32.hex_9c.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_traceOne_holds
import Theorems.hex_40.hex_49.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_z_orth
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOnto
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Saturated
namespace Formalism.L2.SG.Pf.TupOnto
theorem _root_.solution : TupLift.NLamOnto := by
  intro D w G Λ hΛ hT U hU hi
  obtain ⟨f, L, hff, hef, hL, hzL, hΛeq⟩ := Formalism.L2.SG.Closed.IsSplitRow_holds D w G Λ hΛ
  have hUn : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ := hΛ.2.1.2.1
  have hint : ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ o : 𝓞 D.host.E, (o : D.host.E) = (VS D).hT x y := by
    intro x hx y hy
    obtain ⟨o, ho⟩ := PI.SRW.pair_int (VS D) hUn hy hx
    exact ⟨o, ho⟩
  let UX : Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E := fun c a => U c.castSucc a.castSucc
  let v : Fin D.R.rS → D.host.E := fun c => U c.castSucc (Fin.last _)
  have hUX0 : ∀ c b, b < c → UX c b = 0 := fun c b h =>
    (hU c.castSucc b.castSucc).1 (Fin.castSucc_lt_castSucc_iff.2 h)
  have hUX1 : ∀ c, UX c c = 1 := fun c => (hU c.castSucc c.castSucc).2 rfl
  have hgX : ∀ c b, c < b → ∀ x ∈ (aaS D b : Submodule (𝓞 D.host.E) D.host.E),
      x * UX c b ∈ (aaS D c : Submodule (𝓞 D.host.E) D.host.E) := by
    intro c b h x hx
    have := hi c.castSucc b.castSucc (Fin.castSucc_lt_castSucc_iff.2 h) x (by rw [aaF_cs]; exact hx)
    rw [aaF_cs] at this
    exact this
  have hv : ∀ c, v c ∈ aaS D c := by
    intro c
    have := hi c.castSucc (Fin.last _) (Fin.castSucc_lt_last c) 1 (by rw [aaF_last]; exact FractionalIdeal.one_mem_one _)
    rw [aaF_cs, one_mul] at this
    exact this
  have hdetX : UX.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => hUX0 i j hij)]
    simp [hUX1]

  obtain ⟨νX, hisoX, heX, hfX, hfixX, horthX⟩ := levi_exists G.e f G.e_iso hff hef UX hdetX
  have hkeepX := levi_keeps (aaS D) G.e f L hΛeq hff hL hint hUn UX hUX0 hUX1 hgX νX hisoX heX hfX hfixX
  have hνX : νX ∈ NLam Λ (lf D G) := by
    refine ⟨⟨hisoX, gmap_of_isom Λ hUn νX hisoX hkeepX⟩, ?_, ?_⟩
    · intro j x hx
      have hx' : x ∈ Submodule.span D.host.E (G.e '' {i | i.1 < j + 1}) := hx
      show νX x - x ∈ Submodule.span D.host.E (G.e '' {i | i.1 < j})
      clear hx
      induction hx' using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, hi', rfl⟩ := hy
        simp only [Set.mem_setOf_eq] at hi'
        rw [heX i]
        have e1 : ∑ c, UX c i • G.e c - G.e i = ∑ c, (UX c i - if c = i then 1 else 0) • G.e c := by
          simp [sub_smul, Finset.sum_sub_distrib]
        rw [e1]
        refine Submodule.sum_mem _ fun c _ => ?_
        by_cases hc : c.1 < j
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, rfl⟩)
        · have h0 : UX c i - (if c = i then 1 else 0) = 0 := by
            by_cases hci : c = i
            · subst hci; simp [hUX1]
            · rw [if_neg hci, hUX0 c i (lt_of_le_of_ne (Fin.le_iff_val_le_val.2 (by omega)) (Ne.symm hci)),
                sub_zero]
          rw [h0, zero_smul]
          exact Submodule.zero_mem _
      | zero => simp
      | add x y _ _ h h' => rw [map_add, add_sub_add_comm]; exact Submodule.add_mem _ h h'
      | smul c x _ h => rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ h
    · intro x hx
      have hφ : ∀ a, (VS D).hT (G.e a) x = 0 := fun a =>
        (PI.DCRelEquiv.UnitaryGroupMassFormula.mem_orth_iff.mp hx) _ (PI.DCRelEquiv.UnitaryGroupMassFormula.e_mem_X (lf D G) a)
      exact horthX x hφ

  have hzz : (VS D).hT G.z G.z ≠ 0 := by
    rw [G.z_norm]
    exact neg_ne_zero.2 (Nat.cast_ne_zero.2 hT)
  have hprim : ∀ c : D.host.E, c • G.z ∈ Λ → ∃ o : 𝓞 D.host.E, (o : D.host.E) = c := by
    intro c hc
    have hco : c • G.z ∈ orth (VS D) (Xsp (lf D G)) := by
      rw [Formalism.L2.SG.Pf.mem_orth_iff_td]
      intro y hy
      rw [map_smul, Formalism.L2.S.Pv.ClassCounting.orth_span G.e G.z_orth y hy, smul_zero]
    exact hΛ.2.1.2.2.2.2 c ⟨Submodule.mem_sup_left ⟨hc, hco⟩, hco⟩
  obtain ⟨y₀, hy₀, hy₀z⟩ := exists_eigenvalueGLOne_eq_cuspidalLabel_gen (aaS D) G.e f L hΛeq hL hint hUn G.z hzL hzz G.z_orth hprim
  obtain ⟨α, hα⟩ := PI.UnitaryGroupMassFormula.IdCellInSW.traceOne_holds D

  have hea : ∀ c d, (VS D).hT (G.e c) (aE y₀ v d) = 0 := fun c d => by
    rw [hT_aE_right, (hL y₀ hy₀ c).1, mul_zero, neg_zero]
  obtain ⟨νz, hνz, hνzv⟩ := eich_exists Λ hUn (lf D G) (aE y₀ v) (sE (α : D.host.E) y₀ v) hea
    (sE_herm (α : D.host.E) hα y₀ v)
    (eich_keeps (aaS D) G.e f L hΛeq G.e_iso hef hL hint y₀ hy₀ v hv α)
  have hez : ∀ i, νz (G.e i) = G.e i := fun i => by
    rw [hνzv, nil_e G.e _ _ G.e_iso hea i, add_zero]
  have hfc : ∀ i, frame (lf D G) i.castSucc = G.e i := fun i => Formalism.L2.SG.Pf.frame_castSucc_td (lf D G) i
  have hfl : frame (lf D G) (Fin.last _) = G.z := Formalism.L2.SG.Pf.frame_last_td (lf D G)
  refine ⟨νz * νX, Formalism.L2.SG.Pf.nlamPf_mul hνz hνX, fun b => ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [hfc, hfl]
  refine Fin.lastCases ?_ (fun j => ?_) b
  · rw [hfl, LinearEquiv.mul_apply, hfixX G.z (fun a => (hL G.z hzL a).2) G.z_orth, hνzv,
      nilF_orth (lf D G).fl.e _ _ G.z G.z_orth, (hU (Fin.last _) (Fin.last _)).2 rfl, one_smul, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hT_aE_left, hy₀z, mul_one, neg_neg]
  · rw [hfc, LinearEquiv.mul_apply, heX j, map_sum,
      (hU (Fin.last _) j.castSucc).1 (Fin.castSucc_lt_last j), zero_smul, add_zero]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, hez]
end Formalism.L2.SG.Pf.TupOnto
