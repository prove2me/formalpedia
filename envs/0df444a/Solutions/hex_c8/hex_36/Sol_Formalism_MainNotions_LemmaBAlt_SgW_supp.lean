-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.SgW_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:24:18.316587+00:00
-- url     : https://prove2.me/submissions/2f6adc88-5d3d-40fb-a759-783e50eed206

import Definitions.hex_2d.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnCongruence
import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Theorems.hex_1e.hex_a3.Thm_Formalism_MainNotions_LemmaBAlt_plane_card
import Theorems.hex_de.hex_27.Thm_Formalism_MainNotions_LemmaBAlt_costly_iff
import Theorems.hex_95.hex_71.Thm_Formalism_MainNotions_LemmaBAlt_nomL_ne
import Theorems.hex_67.hex_4b.Thm_Formalism_MainNotions_LemmaBAlt_wedgeR_ne
import Theorems.hex_bb.hex_4d.Thm_Formalism_MainNotions_LemmaBAlt_contrR_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {R : Type} [CommRing R] (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ)
    (H : ColOK LL mu c) (j : ℕ) (hj : j ≤ N) :
    ∀ J, SgW R LL mu c j J ≠ 0 →
      (1 ≤ c → J.card = colH (mu ⟨j, by omega⟩) c ∧
        (r ≤ colH (mu ⟨j, by omega⟩) c → ∀ a : Fin (r + K), a.val < r → a ∈ J) ∧
        (colH (mu ⟨j, by omega⟩) c ≤ r → ∀ a ∈ J, a.val < r)) ∧
      (¬ 1 ≤ c → ∀ a ∈ J, r ≤ a.val) := by
  classical
  induction j with
  | zero =>
    intro J hJ
    have : J = ∅ := by
      by_contra hne; exact hJ (by simp only [SgW]; unfold extOne; rw [if_neg hne])
    subst this
    refine ⟨fun hc => ⟨by rw [H.start hc]; simp, fun hr a ha => ?_, by simp⟩, by simp⟩
    rw [H.start hc] at hr; omega
  | succ j ih =>
    intro J hJ
    have h : j < N := hj
    have ih' := ih (by omega)
    simp only [SgW, dif_pos h] at hJ
    unfold colStep at hJ
    have hci := costly_iff mu c j h
    split_ifs at hJ with h1 h2 h3 h4
    ·
      obtain ⟨hv, hN⟩ := H.rise j h h1
      obtain ⟨m, hm, hn, hK⟩ := wedgeR_ne _ _ _ hJ
      have hc := nomL_ne LL mu c _ m hn
      obtain ⟨hcard, hA, hB⟩ := (ih' _ hK).1 h2
      have hmr : r ≤ m.val ↔ r ≤ colH (mu ⟨j, by omega⟩) c := by
        rw [hci] at hc; unfold condUS at hc; simp only [hv, true_and] at hc
        constructor
        · intro hh; rcases hc.mp (Or.inl hh) with ⟨_, x⟩ | ⟨x, _⟩ <;> omega
        · intro hh; rcases hc.mpr (Or.inl ⟨h1, hh⟩) with x | ⟨x, _⟩
          · exact x
          · exact absurd x (by simp)
      have hcJ : J.card = colH (mu ⟨j + 1, by omega⟩) c := by
        rw [Finset.card_erase_of_mem hm] at hcard
        have := Finset.card_pos.mpr ⟨m, hm⟩; omega
      have hsub : colH (mu ⟨j, by omega⟩) c < r → ∀ a ∈ J, a.val < r := by
        intro hlt a ha
        by_cases ham : a = m
        · subst ham; by_contra hh; have := hmr.mp (by omega); omega
        · exact hB (by omega) a (Finset.mem_erase.mpr ⟨ham, ha⟩)
      refine ⟨fun _ => ⟨hcJ, fun hr a ha => ?_, fun hr => hsub (by omega)⟩, fun hc' => absurd h2 hc'⟩
      by_cases hr' : r ≤ colH (mu ⟨j, by omega⟩) c
      · exact Finset.mem_of_mem_erase (hA hr' a ha)
      · have hs := hsub (by omega)
        have : J = univ.filter fun a : Fin (r + K) => a.val < r := by
          refine Finset.eq_of_subset_of_card_le (fun a ha => by simpa using hs a ha) ?_
          rw [plane_card]; omega
        rw [this]; simpa using ha
    ·
      obtain ⟨hv, hN⟩ := H.rise j h h1
      obtain ⟨m, hm, hn, hK⟩ := contrR_ne _ _ _ hJ
      exact ⟨fun hc' => absurd hc' h2, fun _ a ha => (ih' _ hK).2 h2 a (Finset.mem_insert_of_mem ha)⟩
    ·
      obtain ⟨hv, hP⟩ := H.fall j h h3
      obtain ⟨m, hm, hn, hK⟩ := contrR_ne _ _ _ hJ
      have hc := nomL_ne LL mu c _ m hn
      obtain ⟨hcard, hA, hB⟩ := (ih' _ hK).1 h4
      have hmr : m.val < r ↔ colH (mu ⟨j, by omega⟩) c ≤ r := by
        rw [hci] at hc; unfold condUS at hc; simp only [hv, true_and] at hc
        constructor
        · intro hh; rcases hc.mp (Or.inr hh) with ⟨x, _⟩ | ⟨_, x⟩ <;> omega
        · intro hh; rcases hc.mpr (Or.inr ⟨h3, hh⟩) with ⟨x, _⟩ | x
          · exact absurd x (by simp)
          · exact x
      have hcJ : J.card = colH (mu ⟨j + 1, by omega⟩) c := by
        rw [Finset.card_insert_of_notMem hm] at hcard; omega
      have hsup : r < colH (mu ⟨j, by omega⟩) c → ∀ a : Fin (r + K), a.val < r → a ∈ J := by
        intro hlt a ha
        have := hA (by omega) a ha
        rcases Finset.mem_insert.mp this with e | e
        · subst e; have := hmr.mp ha; omega
        · exact e
      refine ⟨fun _ => ⟨hcJ, fun hr => hsup (by omega), fun hr a ha => ?_⟩, fun hc' => absurd h4 hc'⟩
      by_cases hr' : colH (mu ⟨j, by omega⟩) c ≤ r
      · exact hB hr' a (Finset.mem_insert_of_mem ha)
      · have hs := hsup (by omega)
        have : (univ.filter fun a : Fin (r + K) => a.val < r) = J := by
          refine Finset.eq_of_subset_of_card_le (fun a ha => hs a (by simpa using ha)) ?_
          rw [plane_card]; omega
        rw [← this] at ha; simpa using ha
    ·
      obtain ⟨hv, hP⟩ := H.fall j h h3
      obtain ⟨m, hm, hn, hK⟩ := wedgeR_ne _ _ _ hJ
      have hc := nomL_ne LL mu c _ m hn
      have hd := H.dual h4 j (by omega)
      refine ⟨fun hc' => absurd hc' h4, fun _ a ha => ?_⟩
      by_cases ham : a = m
      · subst ham
        by_contra hh
        rw [hci] at hc; unfold condUS at hc
        rcases hc.mp (Or.inr ⟨hv, by omega⟩) with ⟨x, _⟩ | ⟨_, x⟩ <;> omega
      · exact (ih' _ hK).2 h4 a (Finset.mem_erase.mpr ⟨ham, ha⟩)
    ·
      have e : colH (mu ⟨j + 1, by omega⟩) c = colH (mu ⟨j, by omega⟩) c := by omega
      rw [e]; exact ih' J hJ
end Formalism.MainNotions.LemmaBAlt
