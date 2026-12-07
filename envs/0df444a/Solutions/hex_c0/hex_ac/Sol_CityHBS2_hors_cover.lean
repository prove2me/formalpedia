-- Prove2me | solution 1 for CityHBS2.hors_cover
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T17:04:56.876271+00:00
-- url     : https://prove2.me/submissions/0b0b4df3-57ed-4b0f-88c0-9e127828a02e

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

theorem hors_cover' {M : Type} [Fintype M] [DecidableEq M] {t k : ℕ} (Q : Finset M) (m : M)
    (hm : m ∉ Q) :
    prob (fun H : M → Fin k → Fin t => ∀ j, ∃ m' ∈ Q, ∃ j', H m' j' = H m j) ≤
      ((Q.card * k : ℝ) / t) ^ k := by
  classical
  let R := ({m' // m' ≠ m} → Fin k → Fin t)
  let V := (Fin k → Fin t)
  let U : R → Finset (Fin t) := fun r =>
    Q.biUnion (fun m' => if h : m' ≠ m then univ.image (r ⟨m', h⟩) else ∅)
  have hU : ∀ r, (U r).card ≤ Q.card * k := by
    intro r
    refine (card_biUnion_le).trans ?_
    calc ∑ m' ∈ Q, (if h : m' ≠ m then univ.image (r ⟨m', h⟩) else ∅).card
        ≤ ∑ _m' ∈ Q, k := by
          apply sum_le_sum; intro m' _
          split_ifs
          · exact (card_image_le).trans (by simp)
          · simp
      _ = Q.card * k := by simp
  let e : (M → Fin k → Fin t) ≃ R × V :=
    { toFun := fun H => (fun p => H p.1, H m)
      invFun := fun p => fun m' => if h : m' = m then p.2 else p.1 ⟨m', h⟩
      left_inv := by
        intro H; funext m'
        by_cases h : m' = m
        · subst h; simp
        · simp [h]
      right_inv := by
        intro p
        ext ⟨m', h⟩ j
        · simp [h]
        · simp }
  have heq := prob_equiv e (fun H : M → Fin k → Fin t => ∀ j, ∃ m' ∈ Q, ∃ j', H m' j' = H m j)
    (fun p : R × V => ∀ j, p.2 j ∈ U p.1) (by
      intro H
      simp only [e, Equiv.coe_fn_mk, U, mem_biUnion]
      constructor
      · intro h j
        obtain ⟨m', hm', j', hj'⟩ := h j
        have hne : m' ≠ m := fun h => hm (h ▸ hm')
        refine ⟨m', hm', ?_⟩
        rw [dif_pos hne]
        exact mem_image.mpr ⟨j', mem_univ _, hj'⟩
      · intro h j
        obtain ⟨m', hm', hj⟩ := h j
        have hne : m' ≠ m := fun h => hm (h ▸ hm')
        rw [dif_pos hne] at hj
        obtain ⟨j', _, hj'⟩ := mem_image.mp hj
        exact ⟨m', hm', j', hj'⟩)
  rw [heq, prob_eq_card]
  -- count
  have hfilter : ∀ r : R, (univ.filter (fun v : V => ∀ j, v j ∈ U r)) =
      Fintype.piFinset (fun _ : Fin k => U r) := by
    intro r; ext v; simp only [mem_filter, mem_univ, true_and]; exact (Fintype.mem_piFinset).symm
  have hsplit : ((univ.filter (fun p : R × V => ∀ j, p.2 j ∈ U p.1)).card : ℝ) =
      ∑ r : R, ((univ.filter (fun v : V => ∀ j, v j ∈ U r)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl; intro r _
    rw [Finset.card_filter]; push_cast; rfl
  have hcard : ((univ.filter (fun p : R × V => ∀ j, p.2 j ∈ U p.1)).card : ℝ) ≤
      (Fintype.card R : ℝ) * ((Q.card * k : ℕ) : ℝ) ^ k := by
    rw [hsplit]
    calc (∑ r : R, ((univ.filter (fun v : V => ∀ j, v j ∈ U r)).card : ℝ))
        = ∑ r : R, ((U r).card : ℝ) ^ k := by
          apply sum_congr rfl; intro r _
          rw [hfilter, Fintype.card_piFinset]; simp
      _ ≤ ∑ _r : R, ((Q.card * k : ℕ) : ℝ) ^ k := by
          apply sum_le_sum; intro r _
          gcongr; exact_mod_cast hU r
      _ = _ := by simp
  have hcardΩ : (Fintype.card (R × V) : ℝ) = (Fintype.card R : ℝ) * (t : ℝ) ^ k := by
    simp [V, Fintype.card_prod]
  rw [hcardΩ]
  rcases Nat.eq_zero_or_pos (Fintype.card R) with hR | hR
  · rw [hR]; simp only [Nat.cast_zero, zero_mul, div_zero]; positivity
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [pow_zero, mul_one]
      apply div_le_one_of_le₀ _ (by positivity)
      calc _ ≤ ((univ : Finset (R × V)).card : ℝ) := by
            exact_mod_cast card_le_card (filter_subset _ _)
        _ = _ := by simp [V]
    · simp [zero_pow hk.ne']
  have hRp : (0 : ℝ) < Fintype.card R := by exact_mod_cast hR
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at hcard
  nlinarith [pow_pos htp k]

end CityHBS2

open CityHBS CityHBS2 in
theorem solution {M : Type} [Fintype M] [DecidableEq M] {t k : ℕ} (Q : Finset M) (m : M)
    (hm : m ∉ Q) :
    prob (fun H : M → Fin k → Fin t => ∀ j, ∃ m' ∈ Q, ∃ j', H m' j' = H m j) ≤
      ((Q.card * k : ℝ) / t) ^ k :=
  CityHBS2.hors_cover' Q m hm

