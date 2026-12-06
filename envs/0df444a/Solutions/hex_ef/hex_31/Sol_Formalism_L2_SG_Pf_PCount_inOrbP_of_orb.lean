-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.inOrbP_of_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:45:36.937787+00:00
-- url     : https://prove2.me/submissions/a62aba32-2b69-4198-982f-3e0be880f178

import Definitions.hex_ec.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountLoc
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Definitions.hex_03.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOrb
import Theorems.hex_6c.hex_a6.Thm_Formalism_L2_SG_Pf_PCount_pSt_same
import Theorems.hex_d4.hex_64.Thm_Formalism_L2_SG_Pf_PCount_pSt_pSig
import Theorems.hex_c3.hex_f8.Thm_Formalism_L2_SG_Pf_PCount_sameBlock_iff
import Theorems.hex_33.hex_b1.Thm_Formalism_L2_SG_Pf_PCount_bdM_mul
import Theorems.hex_3d.hex_7e.Thm_Formalism_L2_SG_Pf_PCount_bdM_one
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
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b5.hex_5e.Thm_Formalism_L2_SG_Pf_AtPt_blk
import Theorems.hex_c7.hex_66.Thm_Formalism_L2_SG_Pf_AtPt_isLo_mul
import Theorems.hex_9b.hex_bf.Thm_Formalism_L2_SG_Pf_AtPt_isUp_mul
import Theorems.hex_eb.hex_5e.Thm_Formalism_L2_SG_Pf_AtPt_sgF_sgF
import Theorems.hex_88.hex_5a.Thm_Formalism_L2_SG_Pf_LMK_modPt_blocks
import Theorems.hex_24.hex_28.Thm_Formalism_L2_SG_Pf_PCount_isUp_inv
import Theorems.hex_c4.hex_ea.Thm_Formalism_L2_SG_Pf_mapBlocks_snd
import Theorems.hex_be.hex_71.Thm_Formalism_L2_SG_Pf_modPt_blocks
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_ba.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_sameBlock_iff
import Theorems.hex_ca.hex_07.Thm_Formalism_MainNotions_LocalOrbitGerms_Germ_sameBlock_iff
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_c6.hex_d1.Thm_P2M_Formalism_L2_SG_Pf_AtPt_modMat_apply__edd43e0bfb98
import Theorems.hex_93.hex_56.Thm_P2M_Formalism_L2_SG_Pf_PCount_det_up__a51701399162
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_50.hex_c0.Thm_PI_SupportDatumW_mapBlocks_snd
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution {δ : ∀ p : PlF D, (D.s.atP p).Fp} {T T' : ℕ} {p : PlF D} {w : Point D.host.E (D.R.rS + 1)}
    {w₀ : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1)} (hw₀ : modPt δ T T' p w = some w₀) {Y : MatP D p}
    (h : ∃ uL uU : MatP D p, (∀ a, uL a a = 1 ∧ uU a a = 1) ∧ (∀ a b, a < b → uL a b = 0 ∧ uU b a = 0) ∧
      Y = uL * modMat δ T T' p w * uU) : InOrbP δ T T' p w Y := by
  obtain ⟨uL, uU, hd, hz, hY⟩ := h
  have hL : IsLo uL := ⟨fun a => (hd a).1, fun a b hab => (hz a b hab).1⟩
  have hU : IsUp uU := ⟨fun a => (hd a).2, fun a b hab => (hz a b hab).2⟩
  have hsum : (w.1.map Prod.snd).sum = D.R.rS + 1 := w.2.2
  have hbs : ∀ b ∈ w.1, 1 ≤ b.2 := fun b hb => (w.2.1 b hb).2
  set blk : Fin (D.R.rS + 1) → ℕ := fun a => pSt w.1 a.val with hblk
  set σ := sgF w
  have hσσ : ∀ a, σ (σ a) = a := sgF_sgF w
  have hσblk : ∀ a, blk (σ a) = blk a := fun a => pSt_pSig w.1 a.val (by rw [hsum]; exact a.2)
  have hτ : ∀ a b, blk a = blk b → pSz w.1 a.val = pSz w.1 b.val ∧ pTau w.1 a.val = pTau w.1 b.val :=
    fun a b h => pSt_same w.1 hbs a.val b.val (by rw [hsum]; exact a.2) (by rw [hsum]; exact b.2) h
  have hrev : ∀ a b, blk a = blk b → a < b → σ b < σ a := by
    intro a b hab hlt
    obtain ⟨-, -, ea, -, -⟩ := pBlock w.1 a.val (by rw [hsum]; exact a.2)
    obtain ⟨-, -, eb, -, -⟩ := pBlock w.1 b.val (by rw [hsum]; exact b.2)
    have hs := (hτ a b hab).1
    have h1 : blk a = blk b := hab
    simp only [hblk] at h1
    show (σ b).val < (σ a).val
    simp only [σ, sgF]
    have : a.val < b.val := hlt
    omega
  set W := modMat δ T T' p w
  have hW : ∀ a b, W a b = if b = σ a then
      blkMod δ T T' p (1 + pSt w.1 a.val) (pSz w.1 a.val) (pTau w.1 a.val) else 0 := fun a b => modMat_apply' δ T T' p w a b
  set β : MatP D p := bdM blk uU
  set β' : MatP D p := Matrix.of fun a b => β (σ a) (σ b)
  have hβU : IsUp β := by
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · simp only [β, bdM, Matrix.of_apply, if_true, hU.1]
    · simp only [β, bdM, Matrix.of_apply]; split_ifs <;> simp [hU.2 a b hab]
  have hβ'L : IsLo β' := by
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · simp only [β', Matrix.of_apply]; exact hβU.1 _
    · simp only [β', β, bdM, Matrix.of_apply]
      split_ifs with hb
      · rw [hσblk, hσblk] at hb
        exact hU.2 _ _ (hrev a b hb hab)
      · rfl
  have hWβ : W * β = β' * W := by
    ext a b
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single (σ a), Finset.sum_eq_single (σ b)]
    · rw [hW a (σ a), if_pos rfl, hW (σ b) b, if_pos (hσσ b).symm]
      simp only [β', Matrix.of_apply, hσσ, β, bdM]
      split_ifs with hb
      · have hab : blk a = blk (σ b) := (hσblk a).symm.trans (hb.trans (hσblk b).symm)
        obtain ⟨e1, e2⟩ := hτ a (σ b) hab
        have e0 : pSt w.1 a.val = pSt w.1 (σ b).val := hab
        rw [e0, e1, e2]; ring
      · rw [mul_zero, zero_mul]
    · intro c _ hc; rw [hW c b, if_neg (fun h => hc (by rw [h, hσσ])), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc; rw [hW a c, if_neg hc, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hβdet : IsUnit β.det := by rw [det_up' hβU]; exact isUnit_one
  have hβblk : ∀ a c, blk a ≠ blk c → β a c = 0 := fun a c h => by simp [β, bdM, h]
  have hβi : bdM blk β⁻¹ = β⁻¹ := by
    have h1 := bdM_mul blk β β⁻¹ hβblk
    rw [Matrix.mul_nonsing_inv _ hβdet, bdM_one] at h1
    calc bdM blk β⁻¹ = β⁻¹ * (β * bdM blk β⁻¹) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hβdet, Matrix.one_mul]
      _ = β⁻¹ := by rw [← h1, Matrix.mul_one]
  have hβiblk : ∀ a c, blk a ≠ blk c → β⁻¹ a c = 0 := fun a c h => by
    rw [← hβi]; simp [bdM, h]
  obtain ⟨n, hn⟩ : ∃ n : MatP D p, n = β⁻¹ * uU := ⟨_, rfl⟩
  have hn1 : bdM blk n = 1 := by
    rw [hn, bdM_mul blk β⁻¹ uU hβiblk]
    show β⁻¹ * β = 1
    exact Matrix.nonsing_inv_mul _ hβdet
  have hnU : IsUp n := by rw [hn]; exact isUp_mul (isUp_inv hβU) hU
  have huU : uU = β * n := by
    rw [hn, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hβdet, Matrix.one_mul]
  have hY2 : Y = (uL * β') * W * n := by
    rw [hY, huU]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W β n, hWβ]
    simp only [Matrix.mul_assoc]
  have hLβ : IsLo (uL * β') := isLo_mul hL hβ'L
  have hsz : w₀.blocks.map (fun x => (x.2 : ℕ)) = w.1.map Prod.snd := by
    have h1 := modPt_blocks δ T T' p w w₀ hw₀
    have h2 := congrArg (List.map Prod.snd) h1
    simp only [List.map_map] at h2
    rw [PI.SupportDatumW.mapBlocks_snd] at h2
    exact h2
  refine ⟨w₀, hw₀, (fun x => (uL * β') x.1.1 x.1.2, fun y => n y.1.1 y.1.2), ?_⟩
  rw [hY2]
  congr 2
  · ext a b
    simp only [Loc.uLow]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, hLβ.1]
    · rw [if_neg hab]
      by_cases hlt : b < a
      · rw [dif_pos hlt]
      · rw [dif_neg hlt]
        exact hLβ.2 a b (lt_of_le_of_ne (not_lt.1 hlt) hab)
  · ext a b
    simp only [Loc.uUp]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl]
      have := congrFun (congrFun hn1 a) a
      simpa [bdM] using this
    · rw [if_neg hab]
      by_cases hc : a < b ∧ Loc.sameBlock w₀.blocks a b = false
      · rw [dif_pos hc]
      · rw [dif_neg hc]
        by_cases hlt : a < b
        · have hsb : Loc.sameBlock w₀.blocks a b = true := by
            by_contra hf; exact hc ⟨hlt, by simpa using hf⟩
          have hb' := (sameBlock_iff w₀.blocks w.1 hsz a.val b.val (by rw [hsum]; exact a.2)
            (by rw [hsum]; exact b.2)).1 hsb
          have := congrFun (congrFun hn1 a) b
          simp only [bdM, Matrix.of_apply] at this
          rw [if_pos hb', Matrix.one_apply_ne hab] at this
          exact this
        · exact hnU.2 b a (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hab))
end Formalism.L2.SG.Pf.PCount
