-- Prove2me | solution 1 for P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_line_pair__fddcc5f70dcc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:47:46.436889+00:00
-- url     : https://prove2.me/submissions/74b53bdd-1b52-422e-8d5c-3f8ef4200f07

import Mathlib
import Definitions.hex_38.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_YvMemUUE
import Definitions.hex_04.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsomHTSymm
import Theorems.hex_1c.hex_e3.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_isom_hT
import Theorems.hex_c7.hex_df.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_mapLF_fl
import Theorems.hex_8d.hex_9f.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_mapLF_fl_z
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e6.hex_96.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_IsUT_flip
import Theorems.hex_72.hex_e5.Thm_Formalism_L2_Col_SameAt_sup
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e9.hex_50.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_Gflag_swap
import Theorems.hex_33.hex_59.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_Hp_symm
import Theorems.hex_de.hex_93.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_X_le_UUE
import Theorems.hex_82.hex_ce.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_hT_UUE_Hp
import Theorems.hex_ce.hex_eb.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_line_pair
import Theorems.hex_d2.hex_78.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_z_mem_UUE
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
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
import Theorems.hex_5f.hex_1e.Thm_P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_X__le_UUE_0b6f2168374f
import Theorems.hex_d8.hex_31.Thm_P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_z__mem_UUE_8600afa1fa63
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_63.hex_11.Thm_PI_TCS_Tr_sup
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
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
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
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


section
noncomputable section
open Module
open Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.TermOp
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
private theorem mapFlag_fvec' {T0 : E} {γ : S.V ≃ₗ[E] S.V} (h : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (F : FlagG S r T0) (i : Fin (r + 1)) : (mapFlag γ h F).fvec i = γ (F.fvec i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [FlagG.fvec, mapFlag]
  · simp [FlagG.fvec, mapFlag]
private theorem Zhat_mapFlag' {T0 T1 : E} {γ : S.V ≃ₗ[E] S.V} (h : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (F : FlagG S r T0) (F' : FlagG S r T1) :
    Zhat (mapFlag γ h F) (mapFlag γ h F') = Zhat F F' := by
  ext a b
  simp [Zhat, brS, mapFlag_fvec', isom_hT h]
private theorem Gflag_mapFlag {T0 T1 : E} {γ : S.V ≃ₗ[E] S.V} (h : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (F : FlagG S r T0) (F' : FlagG S r T1) :
    Gflag (mapFlag γ h F) (mapFlag γ h F') = Gflag F F' := by
  simp only [Gflag, Dl, Zhat_mapFlag']
private theorem yv_mapFlag {T0 T1 : E} {γ : S.V ≃ₗ[E] S.V} (h : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (F : FlagG S r T0) (F' : FlagG S r T1) :
    yv (mapFlag γ h F) (mapFlag γ h F') = γ (yv F F') := by
  simp only [yv, omp, Dl, Zhat_mapFlag', mapFlag_fvec']
  simp [map_sum, map_smul, mapFlag]
private theorem mapFlag_X' {T0 : E} {γ : S.V ≃ₗ[E] S.V} (h : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (F : FlagG S r T0) : (mapFlag γ h F).X = F.X.map (γ : S.V →ₗ[E] S.V) := by
  simp only [FlagG.X, mapFlag]
  rw [Submodule.map_span, ← Set.range_comp]
  rfl
private theorem mem_Hp_iff_orthogonal {T0 T1 : E} (Λ : Submodule (NumberField.RingOfIntegers E) S.V)
    (hΛ : Submodule.IsLattice E Λ) (F : LFlag S r T0) (F' : LFlag S r T1)
    (hF : IsLift Λ F) (hF' : IsLift Λ F') (h : S.V) :
    h ∈ Hp Λ F F' ↔ ((∀ x ∈ F.fl.X, S.hT x h = 0) ∧ S.hT F.fl.z h = 0 ∧
      (∀ x ∈ F'.fl.X, S.hT x h = 0) ∧ S.hT F'.fl.z h = 0) := by
  constructor
  · intro hh
    exact ⟨fun x hx => hT_UUE_Hp Λ F F' hh (X_le_UUE Λ hΛ F F' hF hF' hx),
      hT_UUE_Hp Λ F F' hh (z_mem_UUE Λ hΛ F F' hF hF'),
      fun x hx => hT_UUE_Hp Λ F F' hh (X'_le_UUE Λ hΛ F F' hF hF' hx),
      hT_UUE_Hp Λ F F' hh (z'_mem_UUE Λ hΛ F F' hF hF')⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have hU : UU Λ F F' ≤ (LinearMap.ker (S.hT.flip h)).restrictScalars
        (NumberField.RingOfIntegers E) := by
      unfold UU
      refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
      · intro x hx
        simpa using h1 x hx.2
      · rw [Submodule.span_singleton_le_iff_mem, hF.2]
        simpa using h2
      · intro x hx
        simpa using h3 x hx.2
      · rw [Submodule.span_singleton_le_iff_mem, hF'.2]
        simpa using h4
    have key : UUE Λ F F' ≤ LinearMap.ker (S.hT.flip h) := by
      unfold UUE spanE
      rw [Submodule.span_le]
      intro u hu
      exact hU hu
    simp only [Hp, orth, Submodule.mem_iInf, LinearMap.mem_ker]
    intro u hu
    simpa using key hu
private theorem isLattice_sup_span_singleton (Λ : Submodule (NumberField.RingOfIntegers E) S.V)
    (hΛ : Submodule.IsLattice E Λ) (v : S.V) :
    Submodule.IsLattice E (Λ ⊔ Submodule.span (NumberField.RingOfIntegers E) {v}) := by
  refine ⟨hΛ.fg.sup (Submodule.fg_span_singleton v), ?_⟩
  rw [eq_top_iff, ← hΛ.span_eq_top]
  exact Submodule.span_mono (SetLike.coe_subset_coe.2 le_sup_left)
private theorem flagG_ext_of_e_eq_of_z_eq {T0 : E} (F G : FlagG S r T0) (he : F.e = G.e) (hz : F.z = G.z) :
    F = G := by
  cases F
  cases G
  simp only at he hz
  subst he
  subst hz
  rfl
end Formalism.L2.SG.NGCut.NormalVectorPairings
end
end

set_option autoImplicit false
noncomputable section
open Module
open Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution (k : ℕ) (hdim : finrank E S.V = k + 2 * r + 1) (Λ : Submodule (NumberField.RingOfIntegers E) S.V)
    (hΛ : Submodule.IsLattice E Λ) (Fl : LFlag S r T) (L0 : LFlag S r T') (γ1 γ2 : S.V ≃ₗ[E] S.V)
    (hγ1 : γ1 ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hγ2 : γ2 ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    (hL : IsLift Λ Fl) (hL1 : IsLift Λ (mapLF γ1 L0)) (hL2 : IsLift Λ (mapLF γ2 L0))
    (hG1 : Gval Fl (mapLF γ1 L0) ≠ 0) (hG12 : Gval Fl (mapLF γ2 L0) = Gval Fl (mapLF γ1 L0))
    (hT' : T' ≠ 0) (hTs' : star T' = T')
    (hTh : Th Λ Fl (mapLF γ1 L0) (mapLF γ2 L0) (γ2 * γ1⁻¹) = Hp Λ Fl (mapLF γ1 L0)) :
    γ2.symm (yv (mapLF γ2 L0).fl Fl.fl) -
        (brS S (γ2.symm (yv (mapLF γ2 L0).fl Fl.fl)) (γ1.symm (yv (mapLF γ1 L0).fl Fl.fl)) /
          brS S (γ1.symm (yv (mapLF γ1 L0).fl Fl.fl)) (γ1.symm (yv (mapLF γ1 L0).fl Fl.fl))) •
        γ1.symm (yv (mapLF γ1 L0).fl Fl.fl) ∈ L0.fl.X ∧
      (brS S (γ2.symm (yv (mapLF γ2 L0).fl Fl.fl)) (γ1.symm (yv (mapLF γ1 L0).fl Fl.fl)) /
          brS S (γ1.symm (yv (mapLF γ1 L0).fl Fl.fl)) (γ1.symm (yv (mapLF γ1 L0).fl Fl.fl))) *
        star (brS S (γ2.symm (yv (mapLF γ2 L0).fl Fl.fl)) (γ1.symm (yv (mapLF γ1 L0).fl Fl.fl)) /
          brS S (γ1.symm (yv (mapLF γ1 L0).fl Fl.fl)) (γ1.symm (yv (mapLF γ1 L0).fl Fl.fl))) = 1 := by
  have hδ : γ1 * γ2⁻¹ ∈ Formalism.HermitianLatticesTheory.isom S.hT := mul_mem hγ1 (inv_mem hγ2)
  set δ := γ1 * γ2⁻¹ with hδd
  set Λ' := Λ ⊔ Submodule.span (NumberField.RingOfIntegers E) {δ Fl.fl.z} with hΛ'd
  have hΛ' : Submodule.IsLattice E Λ' := isLattice_sup_span_singleton Λ hΛ _
  have hle : Λ ≤ Λ' := le_sup_left
  have hL1' : IsLift Λ' (mapLF γ1 L0) := ⟨hle hL1.1, hL1.2⟩
  have hL' : IsLift Λ' Fl := ⟨hle hL.1, hL.2⟩
  have hB : IsLift Λ' (mapLF δ Fl) := by
    refine ⟨?_, ?_⟩
    · rw [mapLF_fl_z hδ]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · simp only [mapLF, dif_pos hδ]
      rw [hL.2]
      rfl
  have eF1 : (mapLF γ1 L0).fl = mapFlag γ1 hγ1 L0.fl := mapLF_fl hγ1 L0
  have eF2 : (mapLF γ2 L0).fl = mapFlag γ2 hγ2 L0.fl := mapLF_fl hγ2 L0
  have eB : (mapLF δ Fl).fl = mapFlag δ hδ Fl.fl := mapLF_fl hδ Fl
  have eflag : mapFlag γ1 hγ1 L0.fl = mapFlag δ hδ (mapFlag γ2 hγ2 L0.fl) := by
    apply flagG_ext_of_e_eq_of_z_eq
    · funext a
      simp [mapFlag, hδd]
    · simp [mapFlag, hδd]
  have hb : yv (mapLF γ1 L0).fl (mapLF δ Fl).fl = δ (yv (mapLF γ2 L0).fl Fl.fl) := by
    rw [eF1, eB, eF2, eflag, yv_mapFlag]
  have hGA : Gval (mapLF γ1 L0) Fl ≠ 0 := by
    simp only [Gval]
    rw [Gflag_swap]
    exact hG1
  have hGB : Gval (mapLF γ1 L0) (mapLF δ Fl) = Gval (mapLF γ1 L0) Fl := by
    have e1 : Gflag (mapLF γ1 L0).fl (mapLF δ Fl).fl = Gflag (mapLF γ2 L0).fl Fl.fl := by
      rw [eF1, eB, eF2, eflag, Gflag_mapFlag]
    have e2 : Gflag (mapLF γ1 L0).fl Fl.fl = Gflag Fl.fl (mapLF γ1 L0).fl := Gflag_swap _ _
    have e3 : Gflag (mapLF γ2 L0).fl Fl.fl = Gflag Fl.fl (mapLF γ2 L0).fl := Gflag_swap _ _
    show Gflag (mapLF γ1 L0).fl (mapLF δ Fl).fl = Gflag (mapLF γ1 L0).fl Fl.fl
    rw [e1, e2, e3]
    exact hG12
  have hTh' : Th Λ' (mapLF γ1 L0) Fl (mapLF δ Fl) δ = Hp Λ' (mapLF γ1 L0) Fl := by
    apply le_antisymm
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hx
      exact hp.1.1.1
    · intro h hh
      have hh1 := (mem_Hp_iff_orthogonal Λ' hΛ' (mapLF γ1 L0) Fl hL1' hL' h).1 hh
      have hh0' : h ∈ Hp Λ (mapLF γ1 L0) Fl := (mem_Hp_iff_orthogonal Λ hΛ (mapLF γ1 L0) Fl hL1 hL h).2 hh1
      have hh0 : h ∈ Hp Λ Fl (mapLF γ1 L0) := by
        rw [Hp_symm]
        exact hh0'
      rw [← hTh] at hh0
      obtain ⟨p, hp, hp1⟩ := Submodule.mem_map.1 hh0
      obtain ⟨⟨⟨hpa, hpb⟩, hpc⟩, hpd⟩ := hp
      have hp1' : p.1 = h := hp1
      have hpc' : p.1 - p.2 ∈ Fl.fl.X := hpc
      have hpd' : (γ2 * γ1⁻¹) p.1 - p.2 ∈ (mapLF γ2 L0).fl.X := hpd
      have c2 := (mem_Hp_iff_orthogonal Λ hΛ Fl (mapLF γ2 L0) hL hL2 p.2).1 hpb
      have hXF1 : (mapLF γ1 L0).fl.X = ((mapLF γ2 L0).fl.X).map (δ : S.V →ₗ[E] S.V) := by
        rw [eF1, eF2, eflag, mapFlag_X']
      have hXB : (mapLF δ Fl).fl.X = (Fl.fl.X).map (δ : S.V →ₗ[E] S.V) := by
        rw [eB, mapFlag_X']
      have hzF1 : (mapLF γ1 L0).fl.z = δ (mapLF γ2 L0).fl.z := by
        rw [mapLF_fl_z hγ1, mapLF_fl_z hγ2]
        simp [hδd]
      have hzB : (mapLF δ Fl).fl.z = δ Fl.fl.z := mapLF_fl_z hδ Fl
      refine Submodule.mem_map.2 ⟨(h, δ p.2), ⟨⟨⟨hh, ?_⟩, ?_⟩, ?_⟩, rfl⟩
      · refine (mem_Hp_iff_orthogonal Λ' hΛ' (mapLF γ1 L0) (mapLF δ Fl) hL1' hB (δ p.2)).2 ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          rw [hXF1] at hx
          obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
          rw [show (δ : S.V →ₗ[E] S.V) y = δ y from rfl, isom_hT hδ]
          exact c2.2.2.1 y hy
        · rw [hzF1, isom_hT hδ]
          exact c2.2.2.2
        · intro x hx
          rw [hXB] at hx
          obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
          rw [show (δ : S.V →ₗ[E] S.V) y = δ y from rfl, isom_hT hδ]
          exact c2.1 y hy
        · rw [hzB, isom_hT hδ]
          exact c2.2.1
      · show h - δ p.2 ∈ Xsp (mapLF γ1 L0)
        show h - δ p.2 ∈ (mapLF γ1 L0).fl.X
        rw [hXF1]
        refine Submodule.mem_map.2 ⟨_, hpd', ?_⟩
        rw [← hp1']
        simp [hδd, map_sub]
      · show δ h - δ p.2 ∈ (mapLF δ Fl).fl.X
        rw [hXB]
        refine Submodule.mem_map.2 ⟨_, hpc', ?_⟩
        rw [← hp1']
        simp [map_sub]
  have LP := line_pair k hdim Λ' hΛ' (mapLF γ1 L0) Fl (mapLF δ Fl) δ hL1' hL' hB hGA hGB hT' hTs' hTh'
  rw [hb] at LP
  set w1 := yv (mapLF γ1 L0).fl Fl.fl with hw1
  set w2 := yv (mapLF γ2 L0).fl Fl.fl with hw2
  have hc1 : brS S (δ w2) w1 = brS S (γ2.symm w2) (γ1.symm w1) := by
    simp only [brS]
    rw [← isom_hT hγ1 (γ1.symm w1) (γ2.symm w2)]
    simp [hδd]
  have hc2 : brS S w1 w1 = brS S (γ1.symm w1) (γ1.symm w1) := by
    simp only [brS]
    rw [← isom_hT hγ1 (γ1.symm w1) (γ1.symm w1)]
    simp
  rw [hc1, hc2] at LP
  refine ⟨?_, LP.2⟩
  have hX : (mapLF γ1 L0).fl.X = L0.fl.X.map (γ1 : S.V →ₗ[E] S.V) := by
    rw [eF1, mapFlag_X']
  have h1 := LP.1
  rw [hX] at h1
  obtain ⟨a, ha, hae⟩ := Submodule.mem_map.1 h1
  convert ha using 1
  apply γ1.injective
  rw [show (γ1 : S.V →ₗ[E] S.V) a = γ1 a from rfl] at hae
  rw [hae]
  simp [hδd, map_sub, map_smul]
end Formalism.L2.SG.NGCut.NormalVectorPairings
