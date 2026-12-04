-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramB.shift_isGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:27:46.012699+00:00
-- url     : https://prove2.me/submissions/ced7cce2-5f73-4d16-aebf-5ff8b9fab4bb

import Mathlib
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_83.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBCut
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUnramB
import Theorems.hex_4a.hex_3a.Thm_Formalism_L2_SG_Pf_LocUnramB_Mono_isGL
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_9d.hex_a6.Thm_Formalism_L2_SG_Pf_AtPt_cond_iff
import Theorems.hex_fb.hex_01.Thm_Formalism_L2_SG_Pf_LocModel_ring_inverse_pow_eq
import Theorems.hex_e5.hex_17.Thm_Formalism_L2_SG_Pf_LocModel_split_none_of_agree
import Theorems.hex_78.hex_73.Thm_Formalism_L2_SG_Pf_last_one
import Theorems.hex_fb.hex_da.Thm_Formalism_L2_SG_Pf_ptMat_last
import Theorems.hex_2d.hex_4f.Thm_Formalism_L2_SG_Pf_zeta_snoc
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_36.hex_92.Thm_P2M_Formalism_L2_SG_Pf_AtPt_ptMat_apply__531ebdec1b43
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_b1.hex_4d.Thm_PI_ProdFormulaE_Base_nontrivial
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramB
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups MeasureTheory Formalism.L2.SG.Pf.AtPt
open Formalism.L2.SG.LsDatumB
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {δ : ∀ p : PlF D, (D.s.atP p).Fp}
  {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep}
namespace Formalism.L2.SG.Pf.LocUnramB
theorem _root_.solution (T T' : ℕ) (w : Point D.host.E (D.R.rS + 1)) (p : PlF D) (hA : Agree δ M p)
    (hg : Good δ M w p) : IsGL (M p).R (modMat δ T T' p w + cornerM p (cornerSh δ T T' p w)) := by
  set H := monoW T T' w p hA hg
  by_cases hD : Dmin w D.R.rS = 0
  · have : cornerSh δ T T' p w = 0 := by unfold cornerSh; rw [if_pos hD]
    rw [this]
    have h0 : cornerM p (0 : (D.s.atP p).Ep) = 0 := by ext a b; simp [cornerM]
    rw [h0, add_zero]
    exact H.isGL
  obtain ⟨l0, t, hb, hs⟩ := last_one w hD
  have hz : zetaOf w = t := zeta_snoc w hD l0 t hb hs
  have ht0 : t ≠ 0 := (w.2.1 (t, 1) (by rw [hb]; simp)).1

  have hpm := ptMat_last w l0 t hb hs
  rw [ptMat_apply'] at hpm
  have hσl : sgF w (Fin.last _) = Fin.last _ := by
    by_contra h
    rw [if_neg (Ne.symm h)] at hpm
    exact ht0 hpm.symm
  rw [if_pos hσl.symm] at hpm
  obtain ⟨c1, c2⟩ := (cond_iff w (Fin.last _)).2 ⟨rfl, hσl⟩
  have hst : pSt w.1 (Fin.last D.R.rS).val = D.R.rS := by
    simp only [Fin.val_last] at c1 c2 ⊢; omega
  have hcl : H.c (Fin.last _) = blkMod δ T T' p (D.R.rS + 1) 1 t := by
    show blkMod δ T T' p (1 + pSt w.1 (Fin.last D.R.rS).val) (pSz w.1 (Fin.last D.R.rS).val)
      (pTau w.1 (Fin.last D.R.rS).val) = _
    rw [c2, hpm, hst, add_comm]
  have hcl' : blkMod δ T T' p (D.R.rS + 1) 1 t = (D.s.atP p).ιE t := by
    have hmem : t ∈ (w.1.map Prod.fst).toFinset := List.mem_toFinset.2 (by rw [hb]; simp)
    have h := hg.2.2.2 t hmem 0 (by simpa using ht0)
    simp only [Fin.val_zero, Nat.cast_zero, add_zero] at h
    exact (blkMod_good T T' p hA hg.1 hg.2.1.1 hg.2.1.2 hg.2.2.1 ht0 h _ _).2.2.2 (by simp only [nu]; omega)
  have hcs : cornerSh δ T T' p w = ((nSh ((D.s.atP p).ιE t) : ℕ) : (D.s.atP p).Ep) := by
    unfold cornerSh; rw [if_neg hD, hz, hcl']

  have htt : (D.s.atP p).ιE t * (D.s.atP p).ιE t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ht0, map_one]
  have hc : ∃ k : Fin 3, IsUnit ((D.s.atP p).ιE t + (((k : Fin 3) : ℕ) : (D.s.atP p).Ep)) :=
    ⟨0, by simpa using IsUnit.of_mul_eq_one _ htt⟩
  set k := hc.choose with hk
  have hku : IsUnit ((D.s.atP p).ιE t + (((k : Fin 3) : ℕ) : (D.s.atP p).Ep)) := hc.choose_spec
  have hnsh : nSh ((D.s.atP p).ιE t) = ((k : Fin 3) : ℕ) := by unfold nSh; rw [dif_pos hc]
  have he : (D.s.atP p).ιE t + (((k : Fin 3) : ℕ) : (D.s.atP p).Ep) =
      (D.s.atP p).ιE (t + (((k : Fin 3) : ℕ) : D.host.E)) := by rw [map_add, map_natCast]
  have hne : t + (((k : Fin 3) : ℕ) : D.host.E) ≠ 0 := by
    intro h0'
    rw [he, h0', map_zero] at hku
    haveI := PI.ProdFormulaE.Base.nontrivial (D.s.atP p)
    exact not_isUnit_zero hku
  have hmem : t ∈ (w.1.map Prod.fst).toFinset := List.mem_toFinset.2 (by rw [hb]; simp)
  obtain ⟨hk1, hk2⟩ := hg.2.2.2 t hmem k hne
  have hsD : (D.s.atP p).split = none := LocModel.split_none_of_agree hA hg.1
  have hR : (M p).R = (D.s.atP p).O := by
    have hRL : (M p).R = (M p).L.O := by simp only [Loc.Model.R, hg.1]
    exact hRL.trans hA.2.2.2.1

  let c' : Fin (D.R.rS + 1) → (D.s.atP p).Ep := fun a =>
    if a = Fin.last _ then (D.s.atP p).ιE (t + (((k : Fin 3) : ℕ) : D.host.E)) else H.c a
  have hσne : ∀ a, a ≠ Fin.last _ → H.σ a ≠ Fin.last _ := fun a ha h =>
    ha (by rw [← H.σσ a, h]; exact hσl)
  have hinvt : Ring.inverse ((D.s.atP p).ιE (t + (((k : Fin 3) : ℕ) : D.host.E))) =
      (D.s.atP p).ιE ((t + (((k : Fin 3) : ℕ) : D.host.E))⁻¹) := by
    have h1 : (D.s.atP p).ιE (t + (((k : Fin 3) : ℕ) : D.host.E)) *
        (D.s.atP p).ιE ((t + (((k : Fin 3) : ℕ) : D.host.E))⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hne, map_one]
    simpa using LocModel.ring_inverse_pow_eq h1 1
  let H' : Mono (M p).R (modMat δ T T' p w + cornerM p (cornerSh δ T T' p w)) :=
    { σ := H.σ
      c := c'
      σσ := H.σσ
      cσ := fun a => by
        by_cases ha : a = Fin.last _
        · have hs' : H.σ a = Fin.last _ := by rw [ha]; exact hσl
          simp only [c', if_pos hs', if_pos ha]
        · simp only [c', if_neg ha, if_neg (hσne a ha)]; exact H.cσ a
      hc := fun a => by
        by_cases ha : a = Fin.last _
        · simp only [c', if_pos ha]; rw [hR]; exact hk1
        · simp only [c', if_neg ha]; exact H.hc a
      hci := fun a => by
        by_cases ha : a = Fin.last _
        · simp only [c', if_pos ha]; rw [hinvt, hR]; exact hk2
        · simp only [c', if_neg ha]; exact H.hci a
      hcu := fun a => by
        by_cases ha : a = Fin.last _
        · simp only [c', if_pos ha]; rw [← he]; exact hku
        · simp only [c', if_neg ha]; exact H.hcu a
      hW := fun a b => by
        rw [Matrix.add_apply, H.hW]
        simp only [cornerM, Matrix.of_apply, c']
        by_cases ha : a = Fin.last _
        · have hs' : H.σ a = Fin.last _ := by rw [ha]; exact hσl
          by_cases hbl : b = Fin.last _
          · have hb' : b = H.σ a := by rw [hs', hbl]
            rw [if_pos hb', if_pos ⟨ha, hbl⟩, if_pos hb', if_pos ha, ha, hcl, hcl', hcs, hnsh, he]
          · have hb' : ¬ b = H.σ a := by rw [hs']; exact hbl
            rw [if_neg hb', if_neg (show ¬ (a = Fin.last D.R.rS ∧ b = Fin.last D.R.rS) from fun h => hbl h.2),
              if_neg hb', add_zero]
        · rw [if_neg (show ¬ (a = Fin.last D.R.rS ∧ b = Fin.last D.R.rS) from fun h => ha h.1), add_zero]
          by_cases hb' : b = H.σ a
          · rw [if_pos hb', if_pos hb', if_neg ha]
          · rw [if_neg hb', if_neg hb'] }
  exact H'.isGL
end Formalism.L2.SG.Pf.LocUnramB
