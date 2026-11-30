-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCech_cechD_polyCochain_d5d91be65417
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:57:46.789046+00:00
-- url     : https://prove2.me/submissions/7b8bf738-7d38-4e20-b372-6b91f54c0804

import Mathlib
import Definitions.hex_d9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenKoszulStep
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open KoszulCech
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCech
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)]
omit [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCech
theorem _root_.solution (V : Ideal (MRingOver S ι)) (f : MRingOver S ι) :
    KH.cechD S ι (MRingOver S ι ⧸ V) 0 (polyCochain V f) = 0 := by
  classical
  set M := MRingOver S ι ⧸ V
  have hres : ∀ F J : ∀ k, Finset (ι k), (∀ l, F l ⊆ J l) →
      KH.cellRes S M F J (LocalizedModule.mk (Ideal.Quotient.mk V f) 1) =
        LocalizedModule.mk (Ideal.Quotient.mk V f) 1 := by
    intro F J hFJ
    have hle : KH.cellMon S F ≤ KH.cellMon S J := by
      apply Submonoid.closure_mono
      rintro g ⟨k, j, hj, rfl⟩
      exact ⟨k, j, hFJ k hj, rfl⟩
    unfold KH.cellRes
    rw [dif_pos hle, ← LocalizedModule.mkLinearMap_apply, IsLocalizedModule.liftOfLE_apply,
      LocalizedModule.mkLinearMap_apply]
  funext J
  obtain ⟨J, hJne, hJ⟩ := J
  rw [KH.cechD]
  erw [LinearMap.pi_apply]
  simp only [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  have hle : (J k).card - 1 ≤ 1 := by
    have : (J k).card - 1 ≤ ∑ l, ((J l).card - 1) :=
      Finset.single_le_sum (f := fun l => (J l).card - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)
    omega
  have hpos := (hJne k).card_pos
  have hface : ∀ x ∈ J k, ∀ y ∈ J k,
      ((∀ l, (Function.update J k ((J k).erase x) l).Nonempty) ∧
        ∑ l, ((Function.update J k ((J k).erase x) l).card - 1) = 0) →
      ((∀ l, (Function.update J k ((J k).erase y) l).Nonempty) ∧
        ∑ l, ((Function.update J k ((J k).erase y) l).card - 1) = 0) := by
    rintro x hx y hy ⟨h1, h2⟩
    have hcard : ∀ l, (Function.update J k ((J k).erase y) l).card =
        (Function.update J k ((J k).erase x) l).card := by
      intro l
      rcases eq_or_ne l k with rfl | hl
      · simp [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hy]
      · simp [Function.update_of_ne hl]
    refine ⟨fun l => Finset.card_pos.mp ?_, ?_⟩
    · rw [hcard]; exact Finset.card_pos.mpr (h1 l)
    · simp only [hcard]; exact h2
  rcases (show (J k).card = 1 ∨ (J k).card = 2 by omega) with h1 | h2
  · obtain ⟨a, hJk⟩ := Finset.card_eq_one.mp h1
    rw [Finset.sum_congr hJk (fun _ _ => rfl), Finset.sum_singleton]
    erw [dif_neg]
    · rfl
    · rintro ⟨hne, -⟩
      have := hne k
      simp [hJk] at this
  · obtain ⟨a, b, hab, hJk⟩ : ∃ a b, a < b ∧ J k = {a, b} := by
      obtain ⟨x, y, hxy, hJk⟩ := Finset.card_eq_two.mp h2
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨x, y, h, hJk⟩
      · exact ⟨y, x, h, by rw [hJk, Finset.pair_comm]⟩
    have ha : a ∈ J k := by rw [hJk]; simp
    have hb : b ∈ J k := by rw [hJk]; simp
    rw [Finset.sum_congr hJk (fun _ _ => rfl), Finset.sum_pair hab.ne]
    by_cases hP : (∀ l, (Function.update J k ((J k).erase a) l).Nonempty) ∧
        ∑ l, ((Function.update J k ((J k).erase a) l).card - 1) = 0
    · erw [dif_pos hP, dif_pos (hface a ha b hb hP)]
      change KH.faceSign J k a • KH.cellRes S M (Function.update J k ((J k).erase a)) J
            (LocalizedModule.mk (Ideal.Quotient.mk V f) 1) +
          KH.faceSign J k b • KH.cellRes S M (Function.update J k ((J k).erase b)) J
            (LocalizedModule.mk (Ideal.Quotient.mk V f) 1) = 0
      rw [hres _ _ (fun l => by
            rcases eq_or_ne l k with rfl | hl
            · simp [Finset.erase_subset]
            · simp [Function.update_of_ne hl]),
        hres _ _ (fun l => by
            rcases eq_or_ne l k with rfl | hl
            · simp [Finset.erase_subset]
            · simp [Function.update_of_ne hl])]
      have hsa : KH.faceSign J k a = (-1) ^ (∑ l ∈ Finset.univ.filter (· < k), ((J l).card - 1)) := by
        unfold KH.faceSign
        rw [hJk]
        simp [Finset.filter_insert, Finset.filter_singleton, not_lt.mpr hab.le]
      have hsb : KH.faceSign J k b = -(-1) ^ (∑ l ∈ Finset.univ.filter (· < k), ((J l).card - 1)) := by
        unfold KH.faceSign
        rw [hJk]
        simp [Finset.filter_insert, Finset.filter_singleton, hab, pow_succ, pow_add]
      erw [hsa, hsb, neg_smul, add_neg_cancel]
    · have hP' := fun h => hP (hface b hb a ha h)
      erw [dif_neg hP, dif_neg hP']
      simp
end GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCech
