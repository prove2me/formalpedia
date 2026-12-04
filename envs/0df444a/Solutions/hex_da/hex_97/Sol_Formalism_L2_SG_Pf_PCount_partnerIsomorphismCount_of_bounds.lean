-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.partnerIsomorphismCount_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:16:38.504809+00:00
-- url     : https://prove2.me/submissions/30d37b1b-2b8b-417c-b5dd-ce90d4551c6b

import Definitions.hex_3c.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCount
import Definitions.hex_e2.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfSteps
import Theorems.hex_06.hex_96.Thm_Formalism_L2_SG_Pf_PCount_leadM_mul
import Theorems.hex_c4.hex_1d.Thm_Formalism_L2_SG_Pf_PCount_clsOf_mk
import Theorems.hex_3d.hex_dc.Thm_Formalism_L2_SG_Pf_PCount_clsOf_map
import Theorems.hex_86.hex_5b.Thm_Formalism_L2_SG_Pf_PCount_nIso_mk_out
import Theorems.hex_74.hex_e5.Thm_Formalism_L2_SG_Pf_PCount_add_cornE_zero
import Theorems.hex_d6.hex_88.Thm_Formalism_L2_SG_Pf_PCount_loUp_of_hyp
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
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
import Theorems.hex_43.hex_86.Thm_Formalism_L2_SG_Pf_PCount_cornE_eq
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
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
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D)
set_option maxHeartbeats 1000000
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution (hT2 : Formalism.MainNotions.ThinScalesBound.T2 D) (hI : IntGenP Zd) (hL : LeadZZ Zd) (hK : ModKind Zd) (hB : BridgeBA) :
    PartnerIsomorphismCount Zd := by
  intro p T T' w w' t₁ f₂' φ φ' hk hT hT' hyp h1 h2 hint2
  have hkd : (Dmin w D.R.rS = 0 ↔ Dmin w' D.R.rS = 0) := by
    have hk' := hk
    unfold kind at hk'
    constructor
    · intro h; by_contra h'; rw [if_pos h, if_neg h'] at hk'; exact absurd hk' (by simp)
    · intro h; by_contra h'; rw [if_neg h', if_pos h] at hk'; exact absurd hk' (by simp)
  obtain ⟨uL, uU, hd, ho, hP1⟩ := h1
  obtain ⟨uL', uU', hd', ho', hP2⟩ := h2
  obtain ⟨hLo, hUp⟩ := loUp_of_hyp hd ho
  obtain ⟨hLo', hUp'⟩ := loUp_of_hyp hd' ho'
  have hT2p := hT2 _ _ (Zd.M p) (Zd.agree p).1 (Vp D p) (locH Zd p) (finrank_Vp p) t₁ hyp.1 t₁.f f₂' φ φ'
    hyp.2.1 hyp.2.2.1 hyp.2.2.2.1 hyp.2.2.2.2.1 hyp.2.2.2.2.2
  dsimp only at hT2p
  have hint1 : ∀ a b, (locH Zd p).ZZplus t₁ a b ∈ (Zd.M p).R := hI p t₁ hyp.1
  have hLZ1 := hL p ((locH Zd p).Zhat t₁.f t₁.f') t₁.T t₁.T'
  have hLZ2 := hL p ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T'
  have hlead1 : leadM ((locH Zd p).ZZplus t₁) D.R.rS = leadM (modMat Zd.δ T T' p w) D.R.rS := by
    rw [hP1]; exact leadM_mul hLo hUp _
  have hlead2 : leadM (Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T') D.R.rS =
      leadM (modMat Zd.δ T T' p w') D.R.rS := by
    rw [hP2]; exact leadM_mul hLo' hUp' _
  by_cases hD : Dmin w D.R.rS = 0
  · have hD' := hkd.1 hD
    have hsh : cornerSh Zd.δ T T' p w = 0 := by unfold cornerSh; rw [if_pos hD]
    have hsh' : cornerSh Zd.δ T T' p w' = 0 := by unfold cornerSh; rw [if_pos hD']
    have e1 : (locH Zd p).ZZplus t₁ + cornE p (cornerSh Zd.δ T T' p w) = (locH Zd p).ZZplus t₁ := by
      rw [hsh]; exact add_cornE_zero _ _
    have e2 : Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T' + cornE p (cornerSh Zd.δ T T' p w') =
        Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T' := by
      rw [hsh']; exact add_cornE_zero _ _
    rw [e1, e2]
    have hl1 : leadM ((locH Zd p).ZZplus t₁) D.R.rS = 0 := hlead1.trans ((hK p T T' w).1 hD)
    have hl2 : leadM (Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T') D.R.rS = 0 :=
      hlead2.trans ((hK p T T' w').1 hD')
    have hDl : (locH Zd p).Dl t₁.f t₁.f' D.R.rS = 0 := hLZ1.1.2 hl1
    have hu1 : IsUnit ((locH Zd p).ZZplus t₁).det := hLZ1.2.2 (hLZ1.1.2 hl1) hyp.1.1.2.2.2.1
    by_cases hu2 : IsUnit (Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T').det
    · rw [clsOf_mk (Zd.M p) _ hint1 hu1, clsOf_mk (Zd.M p) _ hint2 hu2]
      show _ = (Zd.M p).nIso _ _
      rw [nIso_mk_out]
      exact hT2p.1 hDl _ _ rfl rfl
    · have hc2 : clsOf (Zd.M p) (Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T') = none := by
        unfold clsOf; rw [dif_neg (fun h => hu2 h.2)]
      rw [hc2]
      have h0 : ∀ o : Option ((Zd.M p).Cls D.R.rS), nIsoO Zd.M p o none = 0 := fun o => by cases o <;> rfl
      rw [h0, Nat.card_eq_zero]
      left
      constructor
      rintro ⟨Λ₂, hg, -⟩
      exact hu2 (hLZ2.2.2 (hLZ2.1.2 hl2) hg.1.2.2.2.1)
  · have hD' : Dmin w' D.R.rS ≠ 0 := fun h => hD (hkd.2 h)
    have hz : zetaOf w = zetaOf w' := by
      unfold kind at hk; rw [if_neg hD, if_neg hD'] at hk; exact Option.some_inj.1 hk
    obtain ⟨hu1, hcol1, hc1, hs1⟩ := (hK p T T' w).2 hD
    obtain ⟨hu2, hcol2, hc2, -⟩ := (hK p T T' w').2 hD'
    rw [← hz] at hc2
    have hsh : cornerSh Zd.δ T T' p w =
        ((nSh (blkMod Zd.δ T T' p (D.R.rS + 1) 1 (zetaOf w)) : ℕ) : (D.s.atP p).Ep) := by
      unfold cornerSh; rw [if_neg hD]
    have hsh' : cornerSh Zd.δ T T' p w' =
        ((nSh (blkMod Zd.δ T T' p (D.R.rS + 1) 1 (zetaOf w)) : ℕ) : (D.s.atP p).Ep) := by
      unfold cornerSh; rw [if_neg hD', ← hz]
    rw [hsh, hsh', cornE_eq]
    have hl1 : IsUnit (leadM ((locH Zd p).ZZplus t₁) D.R.rS) := hlead1 ▸ hu1
    have hl2 : IsUnit (leadM (Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T') D.R.rS) :=
      hlead2 ▸ hu2
    have hDl : IsUnit ((locH Zd p).Dl t₁.f t₁.f' D.R.rS) := hLZ1.2.1.2 hl1
    have hcard := hT2p.2 hDl (headMat (Zd.M p) _ hint1 hl1) (headMat (Zd.M p) _ hint2 hl2)
      (fun a => ⟨(locH Zd p).ZZplus t₁ a.castSucc (Fin.last _), hint1 _ _⟩)
      (fun a => ⟨Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T' a.castSucc (Fin.last _),
        hint2 _ _⟩)
      (fun a => ⟨(locH Zd p).ZZplus t₁ (Fin.last _) a.castSucc, hint1 _ _⟩)
      (fun a => ⟨Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T' (Fin.last _) a.castSucc,
        hint2 _ _⟩)
      (fun a b => ⟨rfl, rfl⟩) (fun a => ⟨rfl, rfl, rfl, rfl⟩)
    obtain ⟨Z₁, Z₂, e₁, e₂, hb⟩ := hB (Zd.M p) D.R.rS _ _ _ _ _ _ _ _ _ _ hLo hUp hLo' hUp' hP1 hP2
      (fun a => ⟨(hcol1 a).1, (hcol1 a).2, (hcol2 a).1, (hcol2 a).2⟩) hc1 hc2 hs1
      (natCast_mem _ _) (headMat (Zd.M p) _ hint1 hl1) (headMat (Zd.M p) _ hint2 hl2)
      (fun a => ⟨(locH Zd p).ZZplus t₁ a.castSucc (Fin.last _), hint1 _ _⟩)
      (fun a => ⟨Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T' a.castSucc (Fin.last _),
        hint2 _ _⟩)
      (fun a => ⟨(locH Zd p).ZZplus t₁ (Fin.last _) a.castSucc, hint1 _ _⟩)
      (fun a => ⟨Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T' (Fin.last _) a.castSucc,
        hint2 _ _⟩)
      (fun a b => ⟨rfl, rfl⟩) (fun a => ⟨rfl, rfl, rfl, rfl⟩) hint1 hint2
    refine (show Nat.card (locSet Zd p t₁ f₂' φ φ') = _ from hcard).trans ?_
    have c1 : clsOf (Zd.M p) ((locH Zd p).ZZplus t₁ +
        ((nSh (blkMod Zd.δ T T' p (D.R.rS + 1) 1 (zetaOf w)) : ℕ) : (D.s.atP p).Ep) • Ecorner D.R.rS) =
        some (Quotient.mk ((Zd.M p).isoSetoid D.R.rS) Z₁) := by
      have h := clsOf_map (Zd.M p) Z₁; rw [e₁] at h; exact h
    have c2 : clsOf (Zd.M p) (Loc.HermSp.ZZplusOf (Zd.M p) ((locH Zd p).Zhat t₁.f f₂') t₁.T t₁.T' +
        ((nSh (blkMod Zd.δ T T' p (D.R.rS + 1) 1 (zetaOf w)) : ℕ) : (D.s.atP p).Ep) • Ecorner D.R.rS) =
        some (Quotient.mk ((Zd.M p).isoSetoid D.R.rS) Z₂) := by
      have h := clsOf_map (Zd.M p) Z₂; rw [e₂] at h; exact h
    exact hb.trans ((nIso_mk_out _ Z₁ Z₂).symm.trans (congrArg₂ (nIsoO Zd.M p) c1 c2).symm)
end Formalism.L2.SG.Pf.PCount
