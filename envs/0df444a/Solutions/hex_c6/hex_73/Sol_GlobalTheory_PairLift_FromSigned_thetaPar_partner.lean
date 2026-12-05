-- Prove2me | solution 1 for GlobalTheory.PairLift.FromSigned.thetaPar_partner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T23:44:32.655904+00:00
-- url     : https://prove2.me/submissions/a89ff7cb-05ba-4e28-9407-efd473788094

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
import Definitions.hex_36.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParame
import Theorems.hex_92.hex_9e.Thm_GlobalTheory_PairLift_FromSigned_cube_bound
import Theorems.hex_8b.hex_3d.Thm_GlobalTheory_PairLift_FromSigned_gap_bound
import Theorems.hex_9b.hex_dd.Thm_GlobalTheory_PairLift_FromSigned_mem_lst
import Theorems.hex_f7.hex_e4.Thm_GlobalTheory_PairLift_FromSigned_lst_pairwise
import Theorems.hex_56.hex_54.Thm_GlobalTheory_PairLift_FromSigned_sub_mem_blockList
import Theorems.hex_2f.hex_07.Thm_GlobalTheory_PairLift_FromSigned_mem_move
import Theorems.hex_34.hex_80.Thm_GlobalTheory_PairLift_FromSigned_signed_zero_shift
import Theorems.hex_78.hex_6f.Thm_GlobalTheory_PairLift_FromSigned_card_signed_c
import Theorems.hex_eb.hex_b8.Thm_GlobalTheory_PairLift_FromSigned_real_gap
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_a0.hex_11.Thm_GlobalTheory_Chain_ItPairCompare_cross_iff
import Theorems.hex_df.hex_0a.Thm_GlobalTheory_Chain_ItPairCompare_mem_signed
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.PairLift GlobalTheory.PairLift.FromSigned
namespace GlobalTheory.PairLift.FromSigned
theorem _root_.solution : ∀ (t : ℕ) (b : Bool) (c c' : ℚ) (P : SPar) (N : ℕ), 1 ≤ t → P.Nonempty →
    GlobalTheory.SignedHC.IsRegular P → GlobalTheory.SignedHC.InCoset (c + ((t : ℚ) + 1) / 2) (GlobalTheory.SignedHC.entries P) →
    GlobalTheory.SignedHC.FarFrom c (((t : ℚ) + 1) / 2) P → P.card + t ≤ N → 1800 < N → GapOver P (2 * (N : ℚ) ^ 3) →
    GapOver (partner t b c c' P) (2 * (N : ℚ) ^ 3) → ThetaPar t P (partner t b c c' P) c c' := by
  intro t b c c' P N ht hne hreg hco hfar hcard hN hg hg'
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have hc : ∀ x ∈ P, x.1 ≠ c := fun x hx e => by
    have := hfar x.1 (GlobalTheory.SignedHC.fst_mem_entries hx)
    rw [e, sub_self, abs_zero] at this
    linarith
  set al := lst P c true (0 < ·) with hal
  set be := lst P c true (· < 0) with hbe
  set ga := lst P c false (0 < ·) with hga
  set de := lst P c false (· < 0) with hde
  have ha : ∀ e, e ∈ al ↔ (e + c, true) ∈ P ∧ 0 < e := fun e => mem_lst
  have hb : ∀ e, e ∈ be ↔ (e + c, true) ∈ P ∧ e < 0 := fun e => mem_lst
  have hg1 : ∀ e, e ∈ ga ↔ (e + c, false) ∈ P ∧ 0 < e := fun e => mem_lst
  have hd : ∀ e, e ∈ de ↔ (e + c, false) ∈ P ∧ e < 0 := fun e => mem_lst
  have pa : al.Pairwise (· > ·) := lst_pairwise _ _ _ _
  have pb : be.Pairwise (· > ·) := lst_pairwise _ _ _ _
  have pg : ga.Pairwise (· > ·) := lst_pairwise _ _ _ _
  have pd : de.Pairwise (· > ·) := lst_pairwise _ _ _ _
  have inj : ∀ x, (x, true) ∈ P → (x, false) ∈ P → False := fun x h1 h2 => by
    have := hreg _ h1 _ h2 rfl; simp at this
  have hP : P = signed (al ++ be) (ga ++ de) c := by
    ext ⟨x, s⟩
    rw [GlobalTheory.Chain.ItPairCompare.mem_signed]
    simp only [List.mem_append, ha, hb, hg1, hd, sub_add_cancel]
    by_cases hx : (x, s) ∈ P
    · have h0 : x - c ≠ 0 := sub_ne_zero.2 (hc _ hx)
      rcases lt_or_gt_of_ne h0 with h | h <;> cases s <;> simp [hx, h]
    · cases s <;> simp [hx]
  have nd : ∀ {l : List ℚ}, l.Pairwise (· > ·) → l.Nodup := fun h => h.imp fun h => h.ne'
  have hnd : (al ++ be ++ ga ++ de).Nodup := by
    simp only [List.nodup_append, nd pa, nd pb, nd pg, nd pd, List.mem_append, ha, hb, hg1, hd, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro a h1 b h2 rfl; exact lt_asymm h1.2 h2.2
    · rintro a (h1 | h1) b h2 rfl <;> exact inj _ h1.1 h2.1
    · rintro a ((h1 | h1) | h1) b h2 rfl
      · exact inj _ h1.1 h2.1
      · exact inj _ h1.1 h2.1
      · exact lt_asymm h1.2 h2.2
  have hnd' := hnd
  rw [List.append_assoc (al ++ be)] at hnd'
  have h₁ := hnd'.of_append_left
  have h₂ := hnd'.of_append_right
  have hn : al.length + be.length + ga.length + de.length = P.card := by
    conv_rhs => rw [hP]
    rw [card_signed_c h₁ h₂]; simp only [List.length_append]; omega
  have all : ∀ e ∈ al ++ be ++ ga ++ de, ∃ s, (e + c, s) ∈ P := by
    intro e he
    simp only [List.mem_append, ha, hb, hg1, hd] at he
    rcases he with ((h | h) | h) | h <;> exact ⟨_, h.1⟩
  have hA : HypA t al be ga de := by
    refine ⟨ht, ?_, pa, pb, pg, pd, hnd, ?_, ?_, ?_, ?_⟩
    · obtain ⟨⟨x, s⟩, hx⟩ := hne
      rw [hP, GlobalTheory.Chain.ItPairCompare.mem_signed] at hx
      rcases hx with ⟨-, hx⟩ | ⟨-, hx⟩
      · have := List.length_pos_of_mem hx
        rw [List.length_append] at this; omega
      · have := List.length_pos_of_mem hx
        rw [List.length_append] at this; omega
    · intro e he
      simp only [List.mem_append, ha, hg1] at he
      rcases he with h | h <;> exact h.2
    · intro e he
      simp only [List.mem_append, hb, hd] at he
      rcases he with h | h <;> exact h.2
    · intro e he
      obtain ⟨s, h⟩ := all e he
      obtain ⟨z, hz⟩ := hco _ (GlobalTheory.SignedHC.fst_mem_entries h)
      exact ⟨z, by simp only at hz; linarith⟩
    · intro e he
      obtain ⟨s, h⟩ := all e he
      have := hfar _ (GlobalTheory.SignedHC.fst_mem_entries h)
      simpa using this
  have hnt : al.length + be.length + ga.length + de.length + t ≤ N := by omega
  have gapP : ∀ x ∈ signed (al ++ be) (ga ++ de) 0, ∀ y ∈ signed (al ++ be) (ga ++ de) 0, x.2 ≠ y.2 →
      2 * (N : ℚ) ^ 3 < |x.1 - y.1| := by
    intro x hx y hy hs
    have h1 : (x.1 + c, x.2) ∈ P := by rw [hP]; exact signed_zero_shift hx
    have h2 : (y.1 + c, y.2) ∈ P := by rw [hP]; exact signed_zero_shift hy
    have := hg _ h1 _ h2 hs
    simpa using this
  have G1 : GapGt (lamA al be ga de) (((al.length + be.length + ga.length + de.length + t : ℕ) : ℝ) ^ 3) := by
    unfold GapGt lamA
    refine (GlobalTheory.Chain.ItPairCompare.cross_iff (l₁ := al ++ be) (l₂ := ga ++ de) (by simp) (by simp)
      (fun z => (((al.length + be.length + ga.length + de.length + t : ℕ) : ℝ) ^ 3) < |(z : ℝ)|)).2 ?_
    intro x hx y hy hs
    exact real_gap (cube_bound hnt) (gapP x hx y hy hs)
  have G3 : GapGe (lamA al be ga de) (120 * ((al.length + be.length + ga.length + de.length : ℕ) : ℝ) *
      ((min (al.length + be.length) (ga.length + de.length) : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) := by
    unfold GapGe lamA
    refine (GlobalTheory.Chain.ItPairCompare.cross_iff (l₁ := al ++ be) (l₂ := ga ++ de) (by simp) (by simp)
      (fun z => 120 * ((al.length + be.length + ga.length + de.length : ℕ) : ℝ) *
      ((min (al.length + be.length) (ga.length + de.length) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ |(z : ℝ)|)).2 ?_
    intro x hx y hy hs
    refine (real_gap (gap_bound (by omega) (by omega) hN) (gapP x hx y hy hs)).le
  refine ⟨al, be, ga, de, hP, ?_⟩
  cases b
  ·
    have hP' : partner t false c c' P = signed (al ++ de) (ga ++ block t ++ be) c' := by
      ext ⟨y, s⟩
      rw [partner, Finset.mem_union, mem_move hc, GlobalTheory.Chain.ItPairCompare.mem_signed]
      simp only [Finset.mem_image, List.mem_append, ha, hb, hg1, hd, sub_mem_blockList]
      cases s <;> simp <;> tauto
    right
    refine ⟨⟨hA, G1, ?_, G3⟩, hP'⟩
    unfold GapGt lamM'
    have hl : (block t).length = t := by simp [block]
    refine (GlobalTheory.Chain.ItPairCompare.cross_iff (l₁ := al ++ de) (l₂ := ga ++ block t ++ be) (by simp)
      (by simp [hl] <;> omega)
      (fun z => (((al.length + be.length + ga.length + de.length + t : ℕ) : ℝ) ^ 3) < |(z : ℝ)|)).2 ?_
    intro x hx y hy hs
    have h1 : (x.1 + c', x.2) ∈ partner t false c c' P := by rw [hP']; exact signed_zero_shift hx
    have h2 : (y.1 + c', y.2) ∈ partner t false c c' P := by rw [hP']; exact signed_zero_shift hy
    have := hg' _ h1 _ h2 hs
    exact real_gap (cube_bound hnt) (by simpa using this)
  ·
    have hP' : partner t true c c' P = signed (al ++ block t ++ de) (ga ++ be) c' := by
      ext ⟨y, s⟩
      rw [partner, Finset.mem_union, mem_move hc, GlobalTheory.Chain.ItPairCompare.mem_signed]
      simp only [Finset.mem_image, List.mem_append, ha, hb, hg1, hd, sub_mem_blockList]
      cases s <;> simp <;> tauto
    left
    refine ⟨⟨hA, G1, ?_, G3⟩, hP'⟩
    unfold GapGt lamA'
    have hl : (block t).length = t := by simp [block]
    refine (GlobalTheory.Chain.ItPairCompare.cross_iff (l₁ := al ++ block t ++ de) (l₂ := ga ++ be) (by simp [hl] <;> omega)
      (by simp <;> omega)
      (fun z => (((al.length + be.length + ga.length + de.length + t : ℕ) : ℝ) ^ 3) < |(z : ℝ)|)).2 ?_
    intro x hx y hy hs
    have h1 : (x.1 + c', x.2) ∈ partner t true c c' P := by rw [hP']; exact signed_zero_shift hx
    have h2 : (y.1 + c', y.2) ∈ partner t true c c' P := by rw [hP']; exact signed_zero_shift hy
    have := hg' _ h1 _ h2 hs
    exact real_gap (cube_bound hnt) (by simpa using this)
end GlobalTheory.PairLift.FromSigned
