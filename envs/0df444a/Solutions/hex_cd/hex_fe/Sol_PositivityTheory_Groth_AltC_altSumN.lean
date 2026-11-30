-- Prove2me | solution 1 for PositivityTheory.Groth.AltC.altSumN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:10:32.538133+00:00
-- url     : https://prove2.me/submissions/e4a88d2a-9375-4325-8364-380c5c3877ca

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_8d.hex_41.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_AltComb
import Theorems.hex_2e.hex_01.Thm_PositivityTheory_Groth_AltC_cond_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
open Zc.Cos
open PositivityTheory PositivityTheory.Groth PositivityTheory.Groth.AltC
open Classical
namespace PositivityTheory.Groth.AltC
theorem _root_.solution (L : ℕ) (hL : 0 < L) (s : Finset (Finset (Fin L))) (hs : ∀ S, S ∈ s ↔ ∀ a ∈ S, (a : ℕ) ≠ 0)
    {h : ℕ} (b l : Fin h → ℕ) (hl : ∀ i, 0 < l i) (f : Finset (Fin L) → ℤ)
    (hf : ∀ S, f S = (-1) ^ S.card * if Cond L (S.map Fin.valEmbedding) b l then 1 else 0) :
    ∑ S ∈ s, f S = if h = 1 ∧ ∀ i, b i = 0 ∧ l i = L then (-1) ^ (L - 1) else 0 := by
  have hcond : ∀ S : Finset (Fin L), Cond L (S.map Fin.valEmbedding) b l ↔ (∀ i, b i + l i ≤ L) ∧
      (∀ x < L, ∃! i, b i ≤ x ∧ x < b i + l i) ∧
      (∀ i x, b i < x → x < b i + l i → ∃ a ∈ S, (a : ℕ) = x) := by
    intro S
    rw [cond_iff hl]
    simp [Finset.mem_map]
  by_cases hB : (∀ i, b i + l i ≤ L) ∧ (∀ x < L, ∃! i, b i ≤ x ∧ x < b i + l i)
  swap
  · rw [if_neg]
    · apply Finset.sum_eq_zero
      intro S _
      rw [hf, if_neg, mul_zero]
      rw [hcond]
      exact fun H => hB ⟨H.1, H.2.1⟩
    · rintro ⟨rfl, hbl⟩
      apply hB
      refine ⟨fun i => by rw [(hbl i).1, (hbl i).2]; simp, fun x hx => ⟨0, ?_, fun j _ => Subsingleton.elim _ _⟩⟩
      show b 0 ≤ x ∧ x < b 0 + l 0
      rw [(hbl 0).1, (hbl 0).2]
      exact ⟨Nat.zero_le _, by omega⟩
  obtain ⟨hb, hP⟩ := hB
  by_cases hz : ∃ j, b j ≠ 0
  · obtain ⟨j, hj⟩ := hz
    rw [if_neg (by rintro ⟨_, hbl⟩; exact hj (hbl j).1)]
    have hjL : b j < L := by have := hb j; have := hl j; omega
    set a : Fin L := ⟨b j, hjL⟩ with ha_def
    have hint : ∀ i x, b i < x → x < b i + l i → x ≠ (a : ℕ) := by
      intro i x h1 h2 hx
      rw [ha_def] at hx
      simp only at hx
      subst hx
      obtain ⟨k, _, hu⟩ := hP (b j) hjL
      have e1 := hu i ⟨h1.le, h2⟩
      have e2 := hu j ⟨le_rfl, by have := hl j; omega⟩
      rw [← e2] at e1
      subst e1
      omega
    have hg : ∀ S : Finset (Fin L), (if a ∈ S then S.erase a else insert a S).map Fin.valEmbedding =
        (if a ∈ S then S.erase a else insert a S).map Fin.valEmbedding := fun _ => rfl
    have hc : ∀ S : Finset (Fin L), Cond L ((if a ∈ S then S.erase a else insert a S).map Fin.valEmbedding) b l ↔
        Cond L (S.map Fin.valEmbedding) b l := by
      intro S
      rw [hcond, hcond]
      refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => forall_congr' fun x =>
        imp_congr_right fun h1 => imp_congr_right fun h2 => ?_
      have hxa := hint i x h1 h2
      constructor
      · rintro ⟨a', ha', rfl⟩
        refine ⟨a', ?_, rfl⟩
        split_ifs at ha' with haS
        · exact Finset.mem_of_mem_erase ha'
        · rcases Finset.mem_insert.1 ha' with h | h
          · exact absurd (congrArg Fin.val h) hxa
          · exact h
      · rintro ⟨a', ha', rfl⟩
        refine ⟨a', ?_, rfl⟩
        have : a' ≠ a := fun h => hxa (congrArg Fin.val h)
        split_ifs
        · exact Finset.mem_erase.2 ⟨this, ha'⟩
        · exact Finset.mem_insert_of_mem ha'
    have hcard : ∀ S : Finset (Fin L), (-1 : ℤ) ^ (if a ∈ S then S.erase a else insert a S).card =
        -(-1) ^ S.card := by
      intro S
      split_ifs with haS
      · rw [Finset.card_erase_of_mem haS]
        have : 0 < S.card := Finset.card_pos.2 ⟨a, haS⟩
        obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by omega⟩
        rw [hn, pow_succ]
        simp
      · rw [Finset.card_insert_of_notMem haS, pow_succ]
        ring
    refine Finset.sum_involution (fun S _ => if a ∈ S then S.erase a else insert a S) ?_ ?_ ?_ ?_
    · intro S _
      rw [hf, hf, hcard, hc]
      ring
    · intro S _ _
      split_ifs with haS
      · exact fun h => Finset.notMem_erase a S (by rw [h]; exact haS)
      · exact fun h => haS (by rw [← h]; exact Finset.mem_insert_self a S)
    · intro S hS
      rw [hs] at hS ⊢
      intro x hx
      split_ifs at hx
      · exact hS x (Finset.mem_of_mem_erase hx)
      · rcases Finset.mem_insert.1 hx with rfl | h
        · exact hj
        · exact hS x h
    · intro S _
      by_cases haS : a ∈ S
      · simp [haS, Finset.insert_erase]
      · simp [haS]
  · push Not at hz
    obtain ⟨i0, _, hu⟩ := hP 0 hL
    have hall : ∀ i, i = i0 := fun i => hu i ⟨by rw [hz i], by rw [hz i]; have := hl i; omega⟩
    have hh : h = 1 := by
      have : Fintype.card (Fin h) = 1 := Fintype.card_eq_one_iff.2 ⟨i0, hall⟩
      simpa using this
    subst hh
    have hlL : ∀ i, l i = L := by
      intro i
      rw [hall i]
      have := hb i0
      rw [hz] at this
      by_contra hne
      obtain ⟨k, hk, _⟩ := hP (l i0) (by omega)
      rw [hall k, hz] at hk
      omega
    rw [if_pos ⟨rfl, fun i => ⟨hz i, hlL i⟩⟩]
    obtain ⟨S0, hS0def⟩ : ∃ S0 : Finset (Fin L), S0 = Finset.univ.filter (fun a : Fin L => (a : ℕ) ≠ 0) := ⟨_, rfl⟩
    have hS0 : S0 ∈ s := (hs S0).2 (fun a ha => by rw [hS0def] at ha; exact (Finset.mem_filter.1 ha).2)
    rw [Finset.sum_eq_single_of_mem S0 hS0]
    · rw [hf, if_pos, mul_one]
      · congr 1
        obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
        have : S0 = Finset.univ.erase 0 := by
          ext x
          rw [hS0def, Finset.mem_filter, Finset.mem_erase]
          simp only [Finset.mem_univ, true_and, and_true]
          exact ⟨fun hx h => hx (by rw [h]; rfl), fun hx h => hx (Fin.ext (by simpa using h))⟩
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      · rw [hcond]
        refine ⟨hb, hP, fun i x h1 h2 => ⟨⟨x, by rw [hz, hlL] at h2; simpa using h2⟩, ?_, rfl⟩⟩
        rw [hz] at h1
        simp [hS0def]
        omega
    · intro S hS hne
      rw [hf, if_neg, mul_zero]
      rw [hcond]
      rintro ⟨_, _, hT⟩
      apply hne
      ext x
      simp only [hS0def, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        exact (hs S).1 hS x hx
      · intro hx0
        obtain ⟨a', ha', he⟩ := hT i0 x (by rw [hz]; omega) (by rw [hz, hlL]; simp)
        rwa [Fin.ext he] at ha'
end PositivityTheory.Groth.AltC
