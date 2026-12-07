-- Prove2me | solution 1 for SSNonExt.display_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:59:47.779769+00:00
-- url     : https://prove2.me/submissions/1dec98cc-3696-45b0-a05c-ec27bad63b9c

import Mathlib
import Definitions.hex_20.hex_6b.Def_SSNonExt_Hsum

namespace SSNonExt

theorem sum_Omega {b : ℕ} {M : Type*} [AddCommMonoid M] (f : Key b → M) (T : Finset (V b)) :
    ∑ k ∈ Omega T, f k =
      ∑ i ∈ T, f (Branch.C, i) + ∑ i ∈ Tᶜ, (f (Branch.L, i) + f (Branch.R, i)) := by
  classical
  unfold Omega
  rw [Finset.sum_union, Finset.sum_union, Finset.sum_image, Finset.sum_image, Finset.sum_image,
    Finset.sum_add_distrib, add_assoc]
  · intro x _ y _ h; simpa using h
  · intro x _ y _ h; simpa using h
  · intro x _ y _ h; simpa using h
  · rw [Finset.disjoint_left]; intro k hk hk'; simp at hk hk'; grind
  · rw [Finset.disjoint_left]; intro k hk hk'; simp at hk hk'; grind

theorem card_Omega {b : ℕ} (T : Finset (V b)) :
    (Omega T).card = T.card + 2 * Tᶜ.card := by
  rw [Finset.card_eq_sum_ones, sum_Omega (fun _ => (1 : ℕ))]
  simp; ring

theorem vDiff_cases {b : ℕ} (Ext : Key b → Bool) (i : V b) :
    vDiff Ext i = 1 ∨ vDiff Ext i = 3 ∨ vDiff Ext i = -1 ∨ vDiff Ext i = -3 := by
  unfold vDiff hSign
  split_ifs <;> norm_num

theorem Hsum_diff {b : ℕ} (Ext : Key b → Bool) (T : Finset (V b)) :
    Hsum Ext T - Hsum Ext Tᶜ = ∑ i ∈ T, vDiff Ext i - ∑ i ∈ Tᶜ, vDiff Ext i := by
  unfold Hsum vDiff
  rw [sum_Omega, sum_Omega, compl_compl]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem card_V {b : ℕ} (hb : 2 ≤ b) : Fintype.card (V b) = 2 ^ b := by
  rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 b (by omega)

end SSNonExt

open SSNonExt in
theorem solution (b : ℕ) (hb : 2 ≤ b) (Ext : Key b → Bool) :
    (∀ i : V b, Odd (vDiff Ext i) ∧ 1 ≤ |vDiff Ext i|) ∧
      (posSet Ext)ᶜ = Finset.univ.filter (fun i => vDiff Ext i < 0) ∧
      (∀ i ∈ posSet Ext, vDiff Ext i = 1 ∨ vDiff Ext i = 3) ∧
      (∀ i ∈ (posSet Ext)ᶜ, vDiff Ext i = -1 ∨ vDiff Ext i = -3) ∧
      Hsum Ext (posSet Ext) - Hsum Ext (posSet Ext)ᶜ =
        ∑ i ∈ posSet Ext, vDiff Ext i - ∑ i ∈ (posSet Ext)ᶜ, vDiff Ext i ∧
      ∑ i ∈ posSet Ext, vDiff Ext i - ∑ i ∈ (posSet Ext)ᶜ, vDiff Ext i = ∑ i, |vDiff Ext i| ∧
      (2 : ℤ) ^ b ≤ ∑ i, |vDiff Ext i| ∧
      (Omega (posSet Ext)).card + (Omega (posSet Ext)ᶜ).card = 3 * 2 ^ b ∧
      (|(Hsum Ext (posSet Ext) : ℝ)| + |(Hsum Ext (posSet Ext)ᶜ : ℝ)|) /
          (((Omega (posSet Ext)).card : ℝ) + ((Omega (posSet Ext)ᶜ).card : ℝ)) ≤
        max (|(Hsum Ext (posSet Ext) : ℝ)| / ((Omega (posSet Ext)).card : ℝ))
          (|(Hsum Ext (posSet Ext)ᶜ : ℝ)| / ((Omega (posSet Ext)ᶜ).card : ℝ)) ∧
      ((Hsum Ext (posSet Ext) : ℝ) - (Hsum Ext (posSet Ext)ᶜ : ℝ)) / (3 * 2 ^ b) ≤
        (|(Hsum Ext (posSet Ext) : ℝ)| + |(Hsum Ext (posSet Ext)ᶜ : ℝ)|) /
          (((Omega (posSet Ext)).card : ℝ) + ((Omega (posSet Ext)ᶜ).card : ℝ)) ∧
      (1 / 3 : ℝ) ≤
        ((Hsum Ext (posSet Ext) : ℝ) - (Hsum Ext (posSet Ext)ᶜ : ℝ)) / (3 * 2 ^ b) := by
  set T := posSet Ext with hT
  have hc : ∀ i, vDiff Ext i = 1 ∨ vDiff Ext i = 3 ∨ vDiff Ext i = -1 ∨ vDiff Ext i = -3 :=
    vDiff_cases Ext
  have hmem : ∀ i, i ∈ T ↔ 0 < vDiff Ext i := by intro i; simp [hT, posSet]
  have h1 : ∀ i : V b, Odd (vDiff Ext i) ∧ 1 ≤ |vDiff Ext i| := by
    intro i
    rcases hc i with h | h | h | h <;> rw [h] <;> decide
  have h2 : Tᶜ = Finset.univ.filter (fun i => vDiff Ext i < 0) := by
    ext i; simp only [Finset.mem_compl, hmem, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hc i with h | h | h | h <;> rw [h] <;> decide
  have h3 : ∀ i ∈ T, vDiff Ext i = 1 ∨ vDiff Ext i = 3 := by
    intro i hi; rw [hmem] at hi; rcases hc i with h | h | h | h <;> rw [h] at hi ⊢ <;> omega
  have h4 : ∀ i ∈ Tᶜ, vDiff Ext i = -1 ∨ vDiff Ext i = -3 := by
    intro i hi; rw [Finset.mem_compl, hmem] at hi
    rcases hc i with h | h | h | h <;> rw [h] at hi ⊢ <;> omega
  have h5 := Hsum_diff Ext T
  have h6 : ∑ i ∈ T, vDiff Ext i - ∑ i ∈ Tᶜ, vDiff Ext i = ∑ i, |vDiff Ext i| := by
    rw [← Finset.sum_add_sum_compl T (fun i => |vDiff Ext i|), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [abs_of_pos ((hmem i).1 hi)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_compl, hmem] at hi
      rw [abs_of_nonpos (by omega)]
  have h7 : (2 : ℤ) ^ b ≤ ∑ i, |vDiff Ext i| := by
    have : ∑ _i : V b, (1 : ℤ) ≤ ∑ i, |vDiff Ext i| :=
      Finset.sum_le_sum fun i _ => (h1 i).2
    simpa [Finset.card_univ, card_V hb] using this
  have h8 : (Omega T).card + (Omega Tᶜ).card = 3 * 2 ^ b := by
    rw [card_Omega, card_Omega, compl_compl]
    have := Finset.card_add_card_compl T
    rw [card_V hb] at this
    omega
  have hZT : (0 : ℝ) < (Omega T).card := by
    rw [card_Omega]; have := Finset.card_add_card_compl T
    rw [card_V hb] at this
    have : 0 < 2 ^ b := by positivity
    exact_mod_cast (by omega : 0 < T.card + 2 * Tᶜ.card)
  have hZTc : (0 : ℝ) < (Omega Tᶜ).card := by
    rw [card_Omega, compl_compl]; have := Finset.card_add_card_compl T
    rw [card_V hb] at this
    have : 0 < 2 ^ b := by positivity
    exact_mod_cast (by omega : 0 < Tᶜ.card + 2 * T.card)
  have h8R : ((Omega T).card : ℝ) + ((Omega Tᶜ).card : ℝ) = 3 * 2 ^ b := by
    exact_mod_cast h8
  have hdiff : (2 : ℝ) ^ b ≤ (Hsum Ext T : ℝ) - (Hsum Ext Tᶜ : ℝ) := by
    have : (2 : ℤ) ^ b ≤ Hsum Ext T - Hsum Ext Tᶜ := by rw [h5, h6]; exact h7
    exact_mod_cast this
  have hB : (0 : ℝ) < 2 ^ b := by positivity
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, ?_⟩
  · set x := |(Hsum Ext T : ℝ)|
    set y := |(Hsum Ext Tᶜ : ℝ)|
    set p := ((Omega T).card : ℝ)
    set q := ((Omega Tᶜ).card : ℝ)
    have hx : 0 ≤ x := abs_nonneg _
    have hy : 0 ≤ y := abs_nonneg _
    rw [div_le_iff₀ (by positivity)]
    rcases le_total (x / p) (y / q) with h | h
    · rw [max_eq_right h]
      have hx' : x ≤ y / q * p := (div_le_iff₀ hZT).1 h
      have : y = y / q * q := by field_simp
      nlinarith
    · rw [max_eq_left h]
      have hy' : y ≤ x / p * q := (div_le_iff₀ hZTc).1 h
      have : x = x / p * p := by field_simp
      nlinarith
  · rw [h8R]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := le_abs_self (Hsum Ext T : ℝ)
    have := neg_abs_le (Hsum Ext Tᶜ : ℝ)
    linarith
  · rw [le_div_iff₀ (by positivity)]
    linarith
