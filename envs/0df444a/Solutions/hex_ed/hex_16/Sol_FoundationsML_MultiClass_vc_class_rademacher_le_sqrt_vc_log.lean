-- Prove2me | solution 1 for FoundationsML.MultiClass.vc_class_rademacher_le_sqrt_vc_log
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:04.2908+00:00
-- url     : https://prove2.me/submissions/143781a6-07c3-4d3a-bcf3-cdafee309b95

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2
import Definitions.hex_a8.hex_bb.Def_FoundationsML_RademacherVC_HasVCDim
import Theorems.hex_5a.hex_74.Thm_FoundationsML_RademacherVC_sauer_lemma
import Theorems.hex_10.hex_7a.Thm_FoundationsML_MultiClass_binary_class_rademacher_le_sqrt_log_patterns

open FoundationsML.MultiClass FoundationsML.RademacherVC

open Finset in
theorem solution {X : Type*} {m D : ℕ} (hm : 0 < m) (H : Set (X → Bool)) (hHne : H.Nonempty)
    (hVC : HasVCDim H D) (S : Fin m → X) :
    EmpiricalRademacherComplexity
      {g : X → ℝ | ∃ h ∈ H, g = fun x => if h x then (1 : ℝ) else -1} S ≤
      Real.sqrt (2 * D * Real.log (m + 1) / m) := by
  classical
  set H' : Set (X → ℝ) := {g : X → ℝ | ∃ h ∈ H, g = fun x => if h x then (1 : ℝ) else -1}
  set T : Finset (Fin m → Bool) := univ.filter (fun t => ∃ h ∈ H, t = h ∘ S) with hT
  set P : Finset (Fin m → ℝ) := T.image (fun t => fun i => if t i then (1 : ℝ) else -1) with hP
  have hmem : ∀ g ∈ H', (fun i => g (S i)) ∈ P := by
    rintro g ⟨h, hh, rfl⟩
    rw [hP, mem_image]
    exact ⟨h ∘ S, by simp [hT]; exact ⟨h, hh, rfl⟩, rfl⟩
  have hpm : ∀ v ∈ P, ∀ i, v i = 1 ∨ v i = -1 := by
    intro v hv i
    rw [hP, mem_image] at hv
    obtain ⟨t, _, rfl⟩ := hv
    by_cases ht : t i <;> simp [ht]
  have hH'ne : H'.Nonempty := by
    obtain ⟨h, hh⟩ := hHne; exact ⟨_, h, hh, rfl⟩
  have hmas := binary_class_rademacher_le_sqrt_log_patterns hm H' hH'ne S P hmem hpm
  -- counting
  have hTcard : T.card ≤ GrowthFunction H m := by
    have h1 : T.card = Nat.card {t : Fin m → Bool // ∃ h ∈ H, t = h ∘ S} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1]
    unfold GrowthFunction
    apply le_ciSup (f := fun x : Fin m → X => Nat.card {t : Fin m → Bool // ∃ h ∈ H, t = h ∘ x}) _ S
    refine ⟨2 ^ m, ?_⟩
    rintro _ ⟨x, rfl⟩
    show Nat.card {t : Fin m → Bool // ∃ h ∈ H, t = h ∘ x} ≤ 2 ^ m
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_subtype_le _).trans ?_
    simp [Fintype.card_fun, Fintype.card_bool]
  have hsum : ∑ i ∈ range (D + 1), Nat.choose m i ≤ (m + 1) ^ D := by
    rw [add_pow]
    apply sum_le_sum
    intro i hi
    have hiD : i ≤ D := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [one_pow, mul_one]
    calc Nat.choose m i ≤ m ^ i := Nat.choose_le_pow m i
      _ ≤ m ^ i * Nat.choose D i := Nat.le_mul_of_pos_right _ (Nat.choose_pos hiD)
  have hPcard : P.card ≤ (m + 1) ^ D :=
    card_image_le.trans (hTcard.trans ((sauer_lemma H D hVC m).trans hsum))
  have hPpos : (0 : ℝ) < P.card := by
    obtain ⟨g, hg⟩ := hH'ne
    exact_mod_cast Finset.card_pos.2 ⟨_, hmem g hg⟩
  refine hmas.trans (Real.sqrt_le_sqrt ?_)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  apply div_le_div_of_nonneg_right _ hmR.le
  have hlog : Real.log P.card ≤ D * Real.log (m + 1) := by
    rw [← Real.log_pow]
    apply Real.log_le_log hPpos
    exact_mod_cast hPcard
  nlinarith
