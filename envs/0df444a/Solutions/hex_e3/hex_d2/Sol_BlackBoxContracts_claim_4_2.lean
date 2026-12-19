-- Prove2me | solution 1 for BlackBoxContracts.claim_4_2
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:44:07.394326+00:00
-- url     : https://prove2.me/submissions/30b1ceba-325c-48eb-9380-f86dcf2746c9

import Mathlib
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses
import Definitions.hex_53.hex_fd.Def_BlackBoxContracts_Instances

set_option autoImplicit false

open BlackBoxContracts

noncomputable def p3G (n k i : ℕ) (fh : Bool) : ℝ :=
  if i = 0 then pick3 k 0 4 5 else if i + 1 < 2 * n then pick3 k 2 4 5
  else if i + 1 = 2 * n then (if fh then pick3 k 2 5 5 else pick3 k 3 4 6) else pick3 k 4 6 7

theorem p3_decomp (n : ℕ) (hn : 1 ≤ n) (S : Finset (Agents2 n)) :
    table2Reward n S = p3G n (cntXY S) (cnt2n S) (decide (firstHalfIn S)) +
      ((min (cnt2n S) (2 * n - 1) : ℕ) : ℝ) / Real.sqrt n := by
  have hc : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  simp only [table2Reward, p3G]
  by_cases h0 : cnt2n S = 0
  · simp [h0]
  · by_cases h1 : cnt2n S + 1 < 2 * n
    · rw [min_eq_left (by omega)]; simp [h0, h1]
    · rw [min_eq_right (by omega), hc]
      by_cases h2 : cnt2n S + 1 = 2 * n
      · simp [h0, h1, h2]
      · simp [h0, h1, h2]

theorem p3_G_mono (n k k' i i' : ℕ) (fh fh' : Bool) (hk : k ≤ k') (hk' : k' ≤ 2)
    (hi : i ≤ i') (hfh : fh = true → fh' = true) (heq : i = i' → fh = fh') :
    p3G n k i fh ≤ p3G n k' i' fh' := by
  unfold p3G
  interval_cases k' <;> interval_cases k <;> simp only [pick3] <;> norm_num <;>
    split_ifs <;> norm_num <;> simp_all <;> omega

theorem p3_G_low (n k i : ℕ) (fh : Bool) (hk : k ≤ 2) (hne : 1 ≤ k ∨ 1 ≤ i) :
    (if k = 0 then (2 : ℝ) else if k = 1 then 4 else 5) ≤ p3G n k i fh := by
  unfold p3G
  interval_cases k <;> simp only [pick3] <;> norm_num <;> split_ifs <;> norm_num <;> omega

theorem p3_G_up (n k i : ℕ) (fh : Bool) (hk : k ≤ 2) :
    p3G n k i fh ≤ (if k = 0 then (4 : ℝ) else if k = 1 then 6 else 7) := by
  unfold p3G
  interval_cases k <;> simp only [pick3] <;> norm_num <;> split_ifs <;> norm_num

theorem p3_cntXY_le {n : ℕ} (S : Finset (Agents2 n)) : cntXY S ≤ 2 := by
  unfold cntXY
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem p3_cntXY_mono {n : ℕ} {S S' : Finset (Agents2 n)} (h : S ⊆ S') : cntXY S ≤ cntXY S' := by
  unfold cntXY
  exact Finset.card_le_card (Finset.monotone_filter_right _ (fun j _ hj => h hj))

theorem p3_cnt2n_mono {n : ℕ} {S S' : Finset (Agents2 n)} (h : S ⊆ S') : cnt2n S ≤ cnt2n S' := by
  unfold cnt2n
  exact Finset.card_le_card (Finset.monotone_filter_right _ (fun j _ hj => h hj))

theorem p3_cntXY_union {n : ℕ} (S S' : Finset (Agents2 n)) :
    cntXY (S ∪ S') ≤ cntXY S + cntXY S' := by
  unfold cntXY
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro j; simp

theorem p3_cnt2n_union {n : ℕ} (S S' : Finset (Agents2 n)) :
    cnt2n (S ∪ S') ≤ cnt2n S + cnt2n S' := by
  unfold cnt2n
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro j; simp

theorem p3_ne {n : ℕ} (S : Finset (Agents2 n)) (h : S.Nonempty) : 1 ≤ cntXY S ∨ 1 ≤ cnt2n S := by
  obtain ⟨a, ha⟩ := h
  rcases a with j | j
  · left; unfold cntXY; exact Finset.card_pos.mpr ⟨j, by simp [ha]⟩
  · right; unfold cnt2n; exact Finset.card_pos.mpr ⟨j, by simp [ha]⟩

theorem p3_same {n : ℕ} {S S' : Finset (Agents2 n)} (h : S ⊆ S') (he : cnt2n S = cnt2n S') :
    ∀ j, Sum.inr j ∈ S' → Sum.inr j ∈ S := by
  have hsub : (Finset.univ.filter fun j : Fin (2 * n) => Sum.inr j ∈ S) ⊆
      (Finset.univ.filter fun j : Fin (2 * n) => Sum.inr j ∈ S') :=
    Finset.monotone_filter_right _ (fun j _ hj => h hj)
  have heq := Finset.eq_of_subset_of_card_le hsub (by unfold cnt2n at he; omega)
  intro j hj
  have : j ∈ (Finset.univ.filter fun j : Fin (2 * n) => Sum.inr j ∈ S') := by simp [hj]
  rw [← heq] at this
  simpa using this

theorem p3_H_nonneg (n m : ℕ) : 0 ≤ ((m : ℕ) : ℝ) / Real.sqrt n := by positivity

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    IsMonotone (table2Reward n) ∧ IsSubadditive (table2Reward n) := by
  constructor
  · intro S S' h
    rw [p3_decomp n hn, p3_decomp n hn]
    apply add_le_add
    · apply p3_G_mono n _ _ _ _ _ _ (p3_cntXY_mono h) (p3_cntXY_le S') (p3_cnt2n_mono h)
      · intro hf; simp only [decide_eq_true_eq] at hf ⊢
        intro j hj; exact h (hf j hj)
      · intro he
        have := p3_same h he
        simp only [decide_eq_decide]
        constructor
        · intro hf j hj; exact h (hf j hj)
        · intro hf j hj; exact this j (hf j hj)
    · apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact_mod_cast min_le_min_right _ (p3_cnt2n_mono h)
  · intro S S'
    by_cases hS : S = ∅
    · subst hS
      have : table2Reward n ∅ = 0 := by
        simp [table2Reward, cntXY, cnt2n, pick3]
      simp [this]
    by_cases hS' : S' = ∅
    · subst hS'
      have : table2Reward n ∅ = 0 := by
        simp [table2Reward, cntXY, cnt2n, pick3]
      simp [this]
    rw [p3_decomp n hn, p3_decomp n hn, p3_decomp n hn]
    have hH : ((min (cnt2n (S ∪ S')) (2 * n - 1) : ℕ) : ℝ) / Real.sqrt n ≤
        ((min (cnt2n S) (2 * n - 1) : ℕ) : ℝ) / Real.sqrt n +
        ((min (cnt2n S') (2 * n - 1) : ℕ) : ℝ) / Real.sqrt n := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have := p3_cnt2n_union S S'
      exact_mod_cast (by omega : min (cnt2n (S ∪ S')) (2 * n - 1) ≤
        min (cnt2n S) (2 * n - 1) + min (cnt2n S') (2 * n - 1))
    have hG : p3G n (cntXY (S ∪ S')) (cnt2n (S ∪ S')) (decide (firstHalfIn (S ∪ S'))) ≤
        p3G n (cntXY S) (cnt2n S) (decide (firstHalfIn S)) +
        p3G n (cntXY S') (cnt2n S') (decide (firstHalfIn S')) := by
      have u := p3_G_up n (cntXY (S ∪ S')) (cnt2n (S ∪ S')) (decide (firstHalfIn (S ∪ S')))
        (p3_cntXY_le _)
      have l1 := p3_G_low n (cntXY S) (cnt2n S) (decide (firstHalfIn S)) (p3_cntXY_le _)
        (p3_ne S (Finset.nonempty_iff_ne_empty.mpr hS))
      have l2 := p3_G_low n (cntXY S') (cnt2n S') (decide (firstHalfIn S')) (p3_cntXY_le _)
        (p3_ne S' (Finset.nonempty_iff_ne_empty.mpr hS'))
      have hu := p3_cntXY_union S S'
      have b1 := p3_cntXY_le S
      have b2 := p3_cntXY_le S'
      have b3 := p3_cntXY_le (S ∪ S')
      generalize cntXY (S ∪ S') = a at *
      generalize cntXY S = b at *
      generalize cntXY S' = c at *
      interval_cases a <;> interval_cases b <;> interval_cases c <;> simp at u l1 l2 hu ⊢ <;>
        linarith
    linarith
