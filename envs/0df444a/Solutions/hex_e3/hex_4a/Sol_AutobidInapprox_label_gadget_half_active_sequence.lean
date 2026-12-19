-- Prove2me | solution 1 for AutobidInapprox.label_gadget_half_active_sequence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:59:28.22903+00:00
-- url     : https://prove2.me/submissions/8b4bba69-4403-49e1-bd8b-2917a247dc97

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

namespace LGH

set_option linter.unusedSectionVars false

variable (L : Type) [Fintype L] (η M K : ℝ)

theorem ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (by simp at hi'; exact hi')⟩

theorem bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', by simp [h], le_rfl⟩)

theorem val_none (σ : L) : (labelGadget L η M K).val σ none = η * K := by
  simp [labelGadget]

theorem val_self (σ : L) : (labelGadget L η M K).val σ (some σ) = η * M := by
  simp [labelGadget]

theorem val_ne {σ σ' : L} (h : σ ≠ σ') : (labelGadget L η M K).val σ (some σ') = η := by
  simp [labelGadget, h]

theorem bid_eq (m : L → ℝ) (σ : L) (j : Option L) :
    (labelGadget L η M K).bid m σ j = m σ * (labelGadget L η M K).val σ j := rfl

variable (σ₀ : L) (s : ℝ)

def mm : L → ℝ := fun σ => if σ = σ₀ then s else 1

def xx : L → Option L → ℝ := fun σ j =>
  match j with
  | none => if σ = σ₀ then 1 else 0
  | some σ' => if σ = σ' then 1 else 0

theorem mm0 : mm L σ₀ s σ₀ = s := by simp [mm]
theorem mmO {σ : L} (h : σ ≠ σ₀) : mm L σ₀ s σ = 1 := by simp [mm, h]

theorem exists_other (hL : 2 ≤ Fintype.card L) (σ : L) : ∃ σ', σ' ≠ σ :=
  Fintype.exists_ne_of_one_lt_card (by omega) σ

theorem ho_0_none (hL : 2 ≤ Fintype.card L) (hηK : 0 ≤ η * K) :
    (labelGadget L η M K).highestOther (mm L σ₀ s) σ₀ none = η * K := by
  obtain ⟨σ', hne⟩ := exists_other L hL σ₀
  apply le_antisymm
  · apply ho_le _ _ σ₀ none hηK
    intro i' hi'
    rw [bid_eq, val_none, mmO L σ₀ s hi', one_mul]
  · have := bid_le_ho (labelGadget L η M K) (mm L σ₀ s) hne none
    rwa [bid_eq, val_none, mmO L σ₀ s hne, one_mul] at this

theorem ho_0_own (hL : 2 ≤ Fintype.card L) (hη : 0 ≤ η) :
    (labelGadget L η M K).highestOther (mm L σ₀ s) σ₀ (some σ₀) = η := by
  obtain ⟨σ', hne⟩ := exists_other L hL σ₀
  apply le_antisymm
  · apply ho_le _ _ σ₀ (some σ₀) hη
    intro i' hi'
    rw [bid_eq, val_ne L η M K hi', mmO L σ₀ s hi', one_mul]
  · have := bid_le_ho (labelGadget L η M K) (mm L σ₀ s) hne (some σ₀)
    rwa [bid_eq, val_ne L η M K hne, mmO L σ₀ s hne, one_mul] at this

theorem ho_other_own (hη : 0 ≤ η) (hs : 1 ≤ s) {σ : L} (hσ : σ ≠ σ₀) :
    (labelGadget L η M K).highestOther (mm L σ₀ s) σ (some σ) = s * η := by
  apply le_antisymm
  · apply ho_le _ _ σ (some σ) (by positivity)
    intro i' hi'
    rw [bid_eq, val_ne L η M K hi']
    by_cases h0 : i' = σ₀
    · subst h0; rw [mm0]
    · rw [mmO L σ₀ s h0]; nlinarith
  · have := bid_le_ho (labelGadget L η M K) (mm L σ₀ s) (Ne.symm hσ) (some σ)
    rwa [bid_eq, val_ne L η M K (Ne.symm hσ), mm0] at this

theorem sum_opt (f : Option L → ℝ) : ∑ j, f j = f none + ∑ σ', f (some σ') :=
  Fintype.sum_option f

theorem single_some (σ : L) (f : L → ℝ) :
    ∑ σ', (if σ = σ' then (1 : ℝ) else 0) * f σ' = f σ := by
  rw [Finset.sum_eq_single σ]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem row_val (σ : L) :
    ∑ j, xx L σ₀ σ j * (labelGadget L η M K).val σ j =
      (if σ = σ₀ then η * K else 0) + η * M := by
  rw [sum_opt]
  simp only [xx]
  rw [single_some L σ (fun σ' => (labelGadget L η M K).val σ (some σ')), val_self, val_none]
  split_ifs <;> ring

theorem row_pay0 (hL : 2 ≤ Fintype.card L) (hη : 0 ≤ η) (hK : 0 ≤ K) :
    ∑ j, xx L σ₀ σ₀ j * (labelGadget L η M K).highestOther (mm L σ₀ s) σ₀ j = η * K + η := by
  rw [sum_opt]
  simp only [xx, if_true]
  rw [single_some L σ₀ (fun σ' => (labelGadget L η M K).highestOther (mm L σ₀ s) σ₀ (some σ')),
    ho_0_none L η M K σ₀ s hL (by positivity), ho_0_own L η M K σ₀ s hL hη, one_mul]

theorem row_payO (hη : 0 ≤ η) (hs : 1 ≤ s) {σ : L} (hσ : σ ≠ σ₀) :
    ∑ j, xx L σ₀ σ j * (labelGadget L η M K).highestOther (mm L σ₀ s) σ j = s * η := by
  rw [sum_opt]
  simp only [xx, if_neg hσ, zero_mul, zero_add]
  rw [single_some L σ (fun σ' => (labelGadget L η M K).highestOther (mm L σ₀ s) σ (some σ')),
    ho_other_own L η M K σ₀ s hη hs hσ]

theorem avg_const (T : ℕ) (hT : 1 ≤ T) (c : ℝ) :
    (1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, c = c := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have : ((T + 1 - 1 : ℕ) : ℝ) = T := by simp
  rw [this]
  have hT' : (T : ℝ) ≠ 0 := by positivity
  field_simp

end LGH

open LGH in
theorem solution (L : Type) [Fintype L] (hL : 2 ≤ Fintype.card L)
    (σ₀ : L) (η M K s : ℝ) (hη : 0 < η) (hK : 0 ≤ K) (hs1 : 1 ≤ s) (hsM : s ≤ M)
    (T : ℕ) (hT : 1 ≤ T) :
    ∃ (m : L → ℝ) (x : L → Option L → ℝ),
      m σ₀ = s ∧ (∀ σ, σ ≠ σ₀ → m σ = 1) ∧ x σ₀ none = 1 ∧
      (labelGadget L η M K).IsSecondPriceSeq T 0 (fun _ => m) (fun _ => x) ∧
      (labelGadget L η M K).seqRevenue T (fun _ => m) (fun _ => x) =
        η * (K + 1 + ((Fintype.card L : ℝ) - 1) * s) ∧
      (labelGadget L η M K).seqWelfare T (fun _ => x) =
        η * ((Fintype.card L : ℝ) * M + K) := by
  have hM : 1 ≤ M := le_trans hs1 hsM
  have hpay : ∀ σ, ∑ j, xx L σ₀ σ j * (labelGadget L η M K).highestOther (mm L σ₀ s) σ j =
      if σ = σ₀ then η * K + η else s * η := by
    intro σ
    by_cases h : σ = σ₀
    · subst h; rw [if_pos rfl, row_pay0 L η M K _ s hL hη.le hK]
    · rw [if_neg h, row_payO L η M K σ₀ s hη.le hs1 h]
  have hval := row_val L η M K σ₀
  have hcard : ((Finset.univ.erase σ₀).card : ℝ) = (Fintype.card L : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have : 1 ≤ Fintype.card L := by omega
    push_cast [this]; ring
  have hrev : ∑ i, ∑ j, xx L σ₀ i j * (labelGadget L η M K).highestOther (mm L σ₀ s) i j =
      η * (K + 1 + ((Fintype.card L : ℝ) - 1) * s) := by
    rw [Finset.sum_congr rfl (fun i _ => hpay i), ← Finset.add_sum_erase _ _ (Finset.mem_univ σ₀),
      if_pos rfl]
    rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi)), Finset.sum_const,
      nsmul_eq_mul, hcard]
    ring
  have hwel : ∑ i, ∑ j, xx L σ₀ i j * (labelGadget L η M K).val i j =
      η * ((Fintype.card L : ℝ) * M + K) := by
    rw [Finset.sum_congr rfl (fun i _ => hval i), Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  refine ⟨mm L σ₀ s, xx L σ₀, mm0 L σ₀ s, fun σ h => mmO L σ₀ s h, by simp [xx], ?_, ?_, ?_⟩
  · refine ⟨hT, fun t _ => ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
    all_goals try dsimp only
    · intro i
      by_cases h : i = σ₀
      · subst h; rw [mm0]; exact ⟨hs1, hsM⟩
      · rw [mmO L σ₀ s h]; exact ⟨le_rfl, hM⟩
    · intro i j
      cases j with
      | none => simp only [xx]; split_ifs <;> norm_num
      | some σ' => simp only [xx]; split_ifs <;> norm_num
    · intro i j hx i'
      cases j with
      | none =>
        simp only [xx] at hx
        split_ifs at hx with h
        · subst h
          rw [bid_eq, bid_eq, val_none, val_none, mm0]
          by_cases h' : i' = i
          · subst h'; rw [mm0]
          · rw [mmO L i s h']; nlinarith [mul_nonneg hη.le hK]
        · norm_num at hx
      | some σ' =>
        simp only [xx] at hx
        split_ifs at hx with h
        · subst h
          rw [bid_eq, bid_eq, val_self]
          have hmi : 1 ≤ mm L σ₀ s i := by
            by_cases h0 : i = σ₀
            · subst h0; rw [mm0]; exact hs1
            · rw [mmO L σ₀ s h0]
          by_cases h' : i' = i
          · subst h'; rw [val_self]
          · rw [val_ne L η M K h']
            have hmi' : mm L σ₀ s i' ≤ s := by
              by_cases h0 : i' = σ₀
              · subst h0; rw [mm0]
              · rw [mmO L σ₀ s h0]; exact hs1
            have a : η * M ≤ mm L σ₀ s i * (η * M) := le_mul_of_one_le_left (by positivity) hmi
            have b : mm L σ₀ s i' * η ≤ s * η := mul_le_mul_of_nonneg_right hmi' hη.le
            have c : s * η ≤ M * η := mul_le_mul_of_nonneg_right hsM hη.le
            linarith
        · norm_num at hx
    · intro j
      cases j with
      | none => simp [xx]
      | some σ' => simp [xx]
    · rw [avg_const T hT, avg_const T hT, hval, hpay i]
      by_cases h : i = σ₀
      · rw [if_pos h, if_pos h]; nlinarith
      · rw [if_neg h, if_neg h]; nlinarith
  · unfold Instance.seqRevenue
    rw [avg_const T hT, hrev]
  · unfold Instance.seqWelfare
    rw [avg_const T hT, hwel]
