-- Prove2me | solution 1 for CityHBS2.wots_checksum
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T17:04:54.33172+00:00
-- url     : https://prove2.me/submissions/5c31473a-05c2-439c-af0e-26f9ad7acc4b

import Definitions.hex_58.hex_65.Def_CityHBS2

namespace CityHBS2
open CityHBS Finset

lemma prob_eq_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 2; congr 1; ext; simp

lemma prob_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (E : α → Prop)
    (F : β → Prop) (h : ∀ a, E a ↔ F (e a)) : prob E = prob F := by
  classical
  rw [prob_eq_card, prob_eq_card, Fintype.card_congr e]
  congr 2
  apply Finset.card_bij (fun a _ => e a)
  · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact (h a).1 ha
  · intro a _ b _ hab; exact e.injective hab
  · intro b hb; refine ⟨e.symm b, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hb ⊢; rw [h]; simpa using hb

lemma prob_mono {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  rw [prob_eq_card, prob_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun w hw => by simp at hw ⊢; exact h w hw)

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F G : Ω → Prop) (h : ∀ w, E w → F w ∨ G w) :
    prob E ≤ prob F + prob G := by
  classical
  rw [prob_eq_card, prob_eq_card, prob_eq_card, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : univ.filter E ⊆ univ.filter F ∪ univ.filter G := by
    intro w hw; simp at hw ⊢; exact h w hw
  exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  classical rw [prob_eq_card]; positivity

end CityHBS2


namespace CityHBS2
open CityHBS Finset

lemma digits_sum (w : ℕ) [NeZero w] (n : ℕ) : ∀ ℓ : ℕ,
    ∑ j : Fin ℓ, ((digits w ℓ n j : ℕ) * w ^ (j : ℕ)) = n % w ^ ℓ
  | 0 => by simp [Nat.mod_one]
  | ℓ + 1 => by
    rw [Fin.sum_univ_castSucc]
    have ih := digits_sum w n ℓ
    simp only [digits, Fin.coe_castSucc, Fin.val_last] at ih ⊢
    rw [ih, Nat.mod_pow_succ]
    ring

lemma checksum_le {w ℓ₁ : ℕ} (m : Fin ℓ₁ → Fin w) : checksum m ≤ ℓ₁ * (w - 1) := by
  unfold checksum
  calc ∑ i, (w - 1 - (m i : ℕ)) ≤ ∑ _i : Fin ℓ₁, (w - 1) := sum_le_sum (fun i _ => Nat.sub_le _ _)
    _ = ℓ₁ * (w - 1) := by simp

lemma digits_mono (w ℓ : ℕ) [NeZero w] (n n' : ℕ) (hn : n < w ^ ℓ) (hn' : n' < w ^ ℓ)
    (h : ∀ j, digits w ℓ n j ≤ digits w ℓ n' j) : n ≤ n' := by
  have e1 := digits_sum w n ℓ
  have e2 := digits_sum w n' ℓ
  rw [Nat.mod_eq_of_lt hn] at e1
  rw [Nat.mod_eq_of_lt hn'] at e2
  rw [← e1, ← e2]
  apply sum_le_sum
  intro j _
  exact Nat.mul_le_mul_right _ (h j)

theorem wots_checksum' (w ℓ₁ ℓ₂ : ℕ) [NeZero w] (hw : 2 ≤ w) (hℓ₂ : 1 ≤ ℓ₂)
    (hcs : ℓ₁ * (w - 1) < w ^ ℓ₂) :
    (∀ m : Fin ℓ₁ → Fin w, ∃ i, (wenc w ℓ₁ ℓ₂ m i : ℕ) < w - 1) ∧
    (∀ m m' : Fin ℓ₁ → Fin w, m ≠ m' → ∃ i, wenc w ℓ₁ ℓ₂ m' i < wenc w ℓ₁ ℓ₂ m i) := by
  constructor
  · intro m
    by_cases hall : ∀ i, (m i : ℕ) = w - 1
    · refine ⟨Fin.natAdd ℓ₁ ⟨0, hℓ₂⟩, ?_⟩
      have hc : checksum m = 0 := by
        unfold checksum; apply sum_eq_zero; intro i _; rw [hall i]; simp
      simp only [wenc, Fin.append_right, digits, hc, Nat.zero_div, Nat.zero_mod]
      omega
    · push_neg at hall
      obtain ⟨i, hi⟩ := hall
      refine ⟨Fin.castAdd ℓ₂ i, ?_⟩
      simp only [wenc, Fin.append_left]
      have := (m i).isLt
      omega
  · intro m m' hne
    by_contra hcon
    push_neg at hcon
    have hmsg : ∀ i, m i ≤ m' i := by
      intro i; have := hcon (Fin.castAdd ℓ₂ i); simpa [wenc, Fin.append_left] using this
    have hdig : ∀ j, digits w ℓ₂ (checksum m) j ≤ digits w ℓ₂ (checksum m') j := by
      intro j; have := hcon (Fin.natAdd ℓ₁ j); simpa [wenc, Fin.append_right] using this
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hlt : m i < m' i := lt_of_le_of_ne (hmsg i) hi
    have hsum : checksum m' < checksum m := by
      unfold checksum
      apply sum_lt_sum
      · intro k _
        have := hmsg k
        have : (m k : ℕ) ≤ m' k := this
        omega
      · refine ⟨i, mem_univ _, ?_⟩
        have : (m i : ℕ) < m' i := hlt
        have := (m' i).isLt
        omega
    have := digits_mono w ℓ₂ _ _ (lt_of_le_of_lt (checksum_le m) hcs)
      (lt_of_le_of_lt (checksum_le m') hcs) hdig
    omega

end CityHBS2

open CityHBS CityHBS2 in
theorem solution (w ℓ₁ ℓ₂ : ℕ) [NeZero w] (hw : 2 ≤ w) (hℓ₂ : 1 ≤ ℓ₂)
    (hcs : ℓ₁ * (w - 1) < w ^ ℓ₂) :
    (∀ m : Fin ℓ₁ → Fin w, ∃ i, (wenc w ℓ₁ ℓ₂ m i : ℕ) < w - 1) ∧
    (∀ m m' : Fin ℓ₁ → Fin w, m ≠ m' → ∃ i, wenc w ℓ₁ ℓ₂ m' i < wenc w ℓ₁ ℓ₂ m i) :=
  CityHBS2.wots_checksum' w ℓ₁ ℓ₂ hw hℓ₂ hcs

