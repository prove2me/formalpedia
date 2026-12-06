-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:47:03.738288+00:00
-- url     : https://prove2.me/submissions/55e43cc4-622d-4e69-a965-3033b71d5402

import Mathlib
import Definitions.hex_0a.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFwd
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Theorems.hex_a9.hex_2e.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_hsw
import Theorems.hex_16.hex_8b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_hT_smulL
import Theorems.hex_af.hex_91.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_spanL
import Theorems.hex_81.hex_30.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_spanR
import Theorems.hex_77.hex_fc.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_fvecC
import Theorems.hex_6c.hex_74.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_hT_f_e
import Theorems.hex_54.hex_1b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_hT_f_X
import Theorems.hex_9c.hex_c2.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_hT_X_X
import Theorems.hex_d9.hex_db.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_gram_flag
import Theorems.hex_87.hex_5f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_hermitian_double_sum_expand
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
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
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_33.hex_b6.Thm_PI_ScalarPairDr_W_eq_zero_of_orth
import Theorems.hex_be.hex_06.Thm_PI_ScalarPairDr_W_mem_orth
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_fa.hex_bf.Thm_PI_TCS_mem_orth
import Theorems.hex_46.hex_07.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_coeffs_zero
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_1b.hex_bc.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_finrank_orth_add
import Theorems.hex_6a.hex_62.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_mem_orth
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
variable {S} {r : ℕ}
variable (S)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP
theorem _root_.solution {T T' : E} (F : FlagG S r T) (P Q : FlagG S r T')
    (hZ : Zhat F P = Zhat F Q) (hG : Gflag F Q ≠ 0)
    (hom : ∀ c : Fin (r + 1) → E, (∀ a, S.hT (F.e a) (∑ b, c b • P.fvec b) = 0) →
      ∑ b, c b • (Q.fvec b - P.fvec b) ∈ F.X) :
    ∃ n : S.V ≃ₗ[E] S.V, (∀ x y, S.hT (n x) (n y) = S.hT x y) ∧ (∀ i, n (F.fvec i) = F.fvec i) ∧
      (∀ b, n (P.fvec b) = Q.fvec b) ∧ (∀ x ∈ orth S F.X, n x - x ∈ F.X) := by
  have hGP : Gflag F P ≠ 0 := by
    have : Gflag F P = Gflag F Q := by unfold Gflag Dl; rw [hZ]
    rwa [this]

  let b₂ : Fin (r + 1) ⊕ Fin (r + 1) → S.V := Sum.elim F.fvec P.fvec
  let tg : Fin (r + 1) ⊕ Fin (r + 1) → S.V := Sum.elim F.fvec Q.fvec
  let U : Submodule E S.V := Submodule.span E (Set.range b₂)
  let W : Submodule E S.V := orth S U
  have hfU : ∀ a, F.fvec a ∈ U := fun a => Submodule.subset_span ⟨Sum.inl a, rfl⟩
  have hpU : ∀ b, P.fvec b ∈ U := fun b => Submodule.subset_span ⟨Sum.inr b, rfl⟩
  have hXU : F.X ≤ U := by
    unfold FlagG.X
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← fvecC F i]
    exact hfU _
  have hW : ∀ w ∈ W, ∀ u ∈ U, S.hT u w = 0 := fun w hw u hu =>
    (PI.UnitaryGroupMassFormula.BetaLUniq.mem_orth S).1 hw u hu
  have hW' : ∀ w ∈ W, ∀ u ∈ U, S.hT w u = 0 := fun w hw u hu => by
    rw [hsw, hW w hw u hu, star_zero]

  have hgram : ∀ i j, S.hT (tg i) (tg j) = S.hT (b₂ i) (b₂ j) := by
    have hz : ∀ a c, S.hT (F.fvec a) (Q.fvec c) = S.hT (F.fvec a) (P.fvec c) := fun a c => by
      have h := congrFun (congrFun hZ a) c
      simp only [Zhat, brS] at h
      exact h.symm
    rintro (a | a) (c | c)
    · rfl
    · exact hz a c
    · show S.hT (Q.fvec a) (F.fvec c) = S.hT (P.fvec a) (F.fvec c)
      rw [hsw S (F.fvec c), hsw S (F.fvec c), hz]
    · exact gram_flag P Q a c

  have hsplit : ∀ (g : Fin (r + 1) ⊕ Fin (r + 1) → E),
      ∑ i, g i • b₂ i = ∑ a, g (Sum.inl a) • F.fvec a + ∑ b, g (Sum.inr b) • P.fvec b := fun g => by
    rw [Fintype.sum_sum_type]; rfl
  have hLI : LinearIndependent E b₂ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := PI.UnitaryGroupMassFormula.BetaLUniq.GN.coeffs_zero F P (fun a => g (Sum.inl a)) (fun b => g (Sum.inr b)) 0
      (by rw [← hsplit, hg]) (fun _ => by simp) (fun _ => by simp) hGP
    rcases i with a | b
    · exact congrFun h.1 a
    · exact congrFun h.2 b
  have hdisj : Disjoint U W := by
    rw [Submodule.disjoint_def]
    intro v hv hvW
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hv
    have h := PI.UnitaryGroupMassFormula.BetaLUniq.GN.coeffs_zero F P (fun a => g (Sum.inl a)) (fun b => g (Sum.inr b))
      (∑ i, g i • b₂ i) (hsplit g) (fun a => hW _ hvW _ (hfU a)) (fun b => hW _ hvW _ (hpU b)) hGP
    have h1 : ∀ a, g (Sum.inl a) = 0 := fun a => congrFun h.1 a
    have h2 : ∀ b, g (Sum.inr b) = 0 := fun b => congrFun h.2 b
    rw [hsplit]
    simp [h1, h2]
  have hcompl : IsCompl U W := by
    refine (Submodule.isCompl_iff_disjoint U W ?_).2 hdisj
    have h : finrank E W + finrank E U = finrank E S.V := PI.UnitaryGroupMassFormula.BetaLUniq.finrank_orth_add S U
    omega
  have hdec : ∀ v : S.V, ∃ g : Fin (r + 1) ⊕ Fin (r + 1) → E, ∃ w ∈ W, v = ∑ i, g i • b₂ i + w := by
    intro v
    have hv : v ∈ U ⊔ W := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hy
    exact ⟨g, w, hw, rfl⟩

  let K : (Fin (r + 1) → E) →ₗ[E] (Fin r → E) :=
    { toFun := fun c a => S.hT (F.e a) (∑ b, c b • P.fvec b)
      map_add' := by
        intro c c'
        funext a
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := by
        intro m c
        funext a
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul, RingHom.id_apply] }
  obtain ⟨k, hkK, hk0⟩ := Submodule.ne_bot_iff _ |>.1 (LinearMap.ker_ne_bot_of_finrank_lt (f := K)
    (by simp))
  have hk : ∀ a, S.hT (F.e a) (∑ b, k b • P.fvec b) = 0 := fun a => congrFun (LinearMap.mem_ker.1 hkK) a
  have hx0 := hom k hk

  let A : F.X →ₗ[E] (Fin (r + 1) → E) := LinearMap.pi fun b => (S.hT (Q.fvec b)).comp F.X.subtype
  have hAinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    exact PI.ScalarPairDr.W.eq_zero_of_orth F Q hG x.2 (fun b => congrFun hx b)
  let ℓ : (Fin (r + 1) → E) →ₗ[E] E := ∑ b, star (k b) • LinearMap.proj b
  have hℓ : ∀ t, ℓ t = ∑ b, star (k b) * t b := fun t => by
    simp [ℓ, LinearMap.sum_apply]
  have hℓcomb : ∀ (x : Fin (r + 1) → S.V) (y : S.V),
      ℓ (fun b => S.hT (x b) y) = S.hT (∑ b, k b • x b) y := fun x y => by
    rw [hℓ, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun b _ => (hT_smulL S _ _ _).symm
  have hrange : LinearMap.range A = LinearMap.ker ℓ := by
    have hle : LinearMap.range A ≤ LinearMap.ker ℓ := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      have e1 : (A x) = fun b => S.hT (Q.fvec b) x := rfl
      rw [e1, hℓcomb]
      have e2 : ∑ b, k b • Q.fvec b = ∑ b, k b • P.fvec b + ∑ b, k b • (Q.fvec b - P.fvec b) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by rw [smul_sub]; abel
      rw [e2, map_add, LinearMap.add_apply, hT_X_X F hx0 x.2, add_zero, hsw,
        spanL S F.e _ hk _ x.2, star_zero]
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h1 : finrank E (LinearMap.range A) = r := by
      rw [LinearMap.finrank_range_of_inj hAinj]
      unfold FlagG.X
      rw [finrank_span_eq_card F.e_indep, Fintype.card_fin]
    have h2 : LinearMap.ker ℓ ≠ ⊤ := by
      obtain ⟨b, hb⟩ := Function.ne_iff.1 hk0
      intro htop
      have : Pi.single b (1 : E) ∈ LinearMap.ker ℓ := by rw [htop]; trivial
      rw [LinearMap.mem_ker, hℓ] at this
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true] at this
      exact hb (by simpa using this)
    have h3 := Submodule.finrank_lt h2
    simp only [Module.finrank_fin_fun] at h3
    omega

  let tw : S.V →ₗ[E] (Fin (r + 1) → E) := LinearMap.pi fun b => S.hT (Q.fvec b - P.fvec b)
  have ht : ∀ w : W, tw w ∈ LinearMap.range A := by
    intro w
    rw [hrange, LinearMap.mem_ker]
    have e1 : tw w = fun b => S.hT (Q.fvec b - P.fvec b) (w : S.V) := rfl
    rw [e1, hℓcomb]
    exact hW _ w.2 _ (hXU hx0)
  let codR : W →ₗ[E] LinearMap.range A := (tw ∘ₗ W.subtype).codRestrict (LinearMap.range A) ht
  let xm : W →ₗ[E] F.X := (LinearEquiv.ofInjective A hAinj).symm.toLinearMap ∘ₗ codR
  have hxm : ∀ (w : W) b, S.hT (Q.fvec b) (xm w : S.V) = S.hT (Q.fvec b - P.fvec b) (w : S.V) := by
    intro w b
    have h := (LinearEquiv.ofInjective A hAinj).apply_symm_apply (codR w)
    have h2 : A (xm w) = tw w := by
      have := congrArg Subtype.val h
      rw [LinearEquiv.ofInjective_apply] at this
      exact this
    exact congrFun h2 b

  let bs := Basis.span hLI
  let Bm : U →ₗ[E] S.V := bs.constr E tg
  let ψ : W →ₗ[E] S.V := W.subtype - F.X.subtype ∘ₗ xm
  let n₀ : S.V →ₗ[E] S.V := LinearMap.ofIsCompl hcompl Bm ψ
  have hn₀b : ∀ i, n₀ (b₂ i) = tg i := by
    intro i
    have e : bs i = ⟨b₂ i, Submodule.subset_span ⟨i, rfl⟩⟩ := Basis.span_apply hLI i
    have := LinearMap.ofIsCompl_apply_left hcompl (φ := Bm) (ψ := ψ) (bs i)
    rw [e] at this
    rw [show b₂ i = ((⟨b₂ i, Submodule.subset_span ⟨i, rfl⟩⟩ : U) : S.V) from rfl, this, ← e]
    exact bs.constr_basis E tg i
  have hn₀w : ∀ (w : S.V) (hw : w ∈ W), n₀ w = w - (xm ⟨w, hw⟩ : S.V) := by
    intro w hw
    have := LinearMap.ofIsCompl_apply_right hcompl (φ := Bm) (ψ := ψ) ⟨w, hw⟩
    exact this
  have hn₀sum : ∀ g : Fin (r + 1) ⊕ Fin (r + 1) → E, n₀ (∑ i, g i • b₂ i) = ∑ i, g i • tg i := by
    intro g
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hn₀b]

  have hperp : ∀ (w : W) i, S.hT (tg i) ((w : S.V) - xm w) = 0 := by
    intro w i
    rcases i with a | b
    · show S.hT (F.fvec a) ((w : S.V) - xm w) = 0
      rw [map_sub, hW _ w.2 _ (hfU a), hT_f_X F a (xm w).2, sub_zero]
    · show S.hT (Q.fvec b) ((w : S.V) - xm w) = 0
      rw [map_sub, hxm, map_sub, LinearMap.sub_apply, hW _ w.2 _ (hpU b)]
      ring
  have hperpS : ∀ (w : W) (g : Fin (r + 1) ⊕ Fin (r + 1) → E),
      S.hT (∑ i, g i • tg i) ((w : S.V) - xm w) = 0 := fun w g =>
    spanL S tg _ (hperp w) _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hsumU : ∀ g : Fin (r + 1) ⊕ Fin (r + 1) → E, ∑ i, g i • b₂ i ∈ U := fun g =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hiso : ∀ x y, S.hT (n₀ x) (n₀ y) = S.hT x y := by
    intro v v'
    obtain ⟨g, w, hw, rfl⟩ := hdec v
    obtain ⟨g', w', hw', rfl⟩ := hdec v'
    rw [map_add n₀, map_add n₀, hn₀sum, hn₀sum, hn₀w w hw, hn₀w w' hw']
    set x := (xm ⟨w, hw⟩ : S.V)
    set x' := (xm ⟨w', hw'⟩ : S.V)
    have hx : x ∈ F.X := (xm ⟨w, hw⟩).2
    have hx' : x' ∈ F.X := (xm ⟨w', hw'⟩).2
    have e1 : S.hT (∑ i, g i • tg i) (w' - x') = 0 := hperpS ⟨w', hw'⟩ g
    have e2 : S.hT (w - x) (∑ i, g' i • tg i) = 0 := by rw [hsw, hperpS ⟨w, hw⟩ g', star_zero]
    have e3 : S.hT (w - x) (w' - x') = S.hT w w' := by
      have a1 := hW' w hw x' (hXU hx')
      have a2 := hW w' hw' x (hXU hx)
      have a3 := hT_X_X F hx hx'
      simp only [map_sub, LinearMap.sub_apply]
      rw [a1, a2, a3]
      ring
    have e4 : S.hT (∑ i, g i • b₂ i) w' = 0 := hW w' hw' _ (hsumU g)
    have e5 : S.hT w (∑ i, g' i • b₂ i) = 0 := hW' w hw _ (hsumU g')
    have e6 : S.hT (∑ i, g i • tg i) (∑ i, g' i • tg i) = S.hT (∑ i, g i • b₂ i) (∑ i, g' i • b₂ i) := by
      rw [hermitian_double_sum_expand, hermitian_double_sum_expand]
      simp only [hgram]
    simp only [map_add, LinearMap.add_apply]
    rw [e1, e2, e3, e4, e5, e6]
  have hinj : Function.Injective n₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact S.nondeg.1 v (fun y => by rw [← hiso v y, hv, map_zero, LinearMap.zero_apply])
  let n : S.V ≃ₗ[E] S.V := LinearEquiv.ofInjectiveEndo n₀ hinj
  have hn : ∀ x, n x = n₀ x := fun x => rfl
  refine ⟨n, fun x y => by rw [hn, hn, hiso], fun i => by rw [hn]; exact hn₀b (Sum.inl i),
    fun b => by rw [hn]; exact hn₀b (Sum.inr b), ?_⟩
  intro v hv
  obtain ⟨g, w, hw, rfl⟩ := hdec v
  have key : n (∑ i, g i • b₂ i + w) - (∑ i, g i • b₂ i + w) =
      ∑ b, g (Sum.inr b) • (Q.fvec b - P.fvec b) - (xm ⟨w, hw⟩ : S.V) := by
    rw [hn, map_add, hn₀sum, hn₀w w hw, hsplit]
    simp only [tg, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [key]
  refine Submodule.sub_mem _ (hom _ fun a => ?_) (xm ⟨w, hw⟩).2
  have heX : F.e a ∈ F.X := Submodule.subset_span ⟨a, rfl⟩
  have h1 := (PI.UnitaryGroupMassFormula.BetaLUniq.mem_orth S).1 hv (F.e a) heX
  have hw0 : S.hT (F.e a) w = 0 := hW w hw (F.e a) (hXU heX)
  have h2 : S.hT (F.e a) (∑ a', g (Sum.inl a') • F.fvec a') = 0 :=
    spanR S F.fvec (F.e a) (fun c => by rw [hsw, hT_f_e, star_zero]) _
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  rw [map_add, hw0, add_zero, hsplit, map_add, h2, zero_add] at h1
  exact h1
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.NMoveP
