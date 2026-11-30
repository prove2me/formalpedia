-- Prove2me | solution 1 for FoundationsML.MultiClass.branching_program_index_decay_sqrt_size
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:57:18.7137+00:00
-- url     : https://prove2.me/submissions/308e2b7b-d448-4660-9c3c-cf5dc48945d9

import Mathlib

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (J N w : ℕ → ℝ)
    (hJ0 : ∀ j, 0 < J j) (hJ1 : ∀ j, J j ≤ 1) (hN0 : N 0 = 1)
    (hN : ∀ j, N (j + 1) ≤ N j + w (j + 1))
    (hw : ∀ j, w (j + 1) ≤ 4 + 3 * Real.log (1 / (γ * J j / 6)) / (γ / 3))
    (hstep : ∀ j, J (j + 1) ≤ (1 + γ / 3) * (1 - γ) * J j + γ * J j / 6) :
    let c : ℝ := 4 + 9 / γ * Real.log (6 / γ)
    let b : ℝ := max 0 (2 / γ * (c - 9 / 4))
    (∀ j, J (j + 1) ≤ (1 - γ / 2) * J j) ∧
    (∀ j, w (j + 1) ≤ 9 / γ * Real.log (1 / J j) + c) ∧
    (∀ j, N j ≤ 9 / γ ^ 2 * Real.log (1 / J j) ^ 2 + b * Real.log (1 / J j) + 1) ∧
    (∀ j, J j ≤ Real.exp (b * γ ^ 2 / 18 - γ * Real.sqrt (N j - 1) / 3)) := by
  intro c b
  set L : ℕ → ℝ := fun j => Real.log (1 / J j) with hL
  have hL0 : ∀ j, 0 ≤ L j := fun j => Real.log_nonneg (by rw [le_div_iff₀ (hJ0 j)]; linarith [hJ1 j])
  have hJL : ∀ j, J j = Real.exp (- L j) := by
    intro j; simp only [hL, one_div, Real.log_inv, neg_neg, Real.exp_log (hJ0 j)]
  have h1 : ∀ j, J (j + 1) ≤ (1 - γ / 2) * J j := by
    intro j; have h := hstep j; have : 0 ≤ γ ^ 2 * J j := by have := hJ0 j; positivity
    have e : (1 + γ / 3) * (1 - γ) * J j + γ * J j / 6 = (1 - γ / 2) * J j - γ ^ 2 * J j / 3 := by ring
    linarith
  have hLstep : ∀ j, L j + γ / 2 ≤ L (j + 1) := by
    intro j
    have hpos : 0 < 1 - γ / 2 := by linarith
    have h := h1 j
    have hl : Real.log (J (j + 1)) ≤ Real.log (1 - γ / 2) + Real.log (J j) := by
      rw [← Real.log_mul hpos.ne' (hJ0 j).ne']
      exact Real.log_le_log (hJ0 _) h
    have hl2 : Real.log (1 - γ / 2) ≤ -(γ / 2) := by
      have := Real.log_le_sub_one_of_pos hpos; linarith
    simp only [hL, one_div, Real.log_inv]
    linarith
  have h2 : ∀ j, w (j + 1) ≤ 9 / γ * L j + c := by
    intro j
    have e : Real.log (1 / (γ * J j / 6)) = Real.log (6 / γ) + L j := by
      simp only [hL]
      rw [← Real.log_mul (by positivity) (by have := hJ0 j; positivity)]
      congr 1; have := hJ0 j; field_simp
    have := hw j
    rw [e] at this
    have e2 : 3 * (Real.log (6 / γ) + L j) / (γ / 3) = 9 / γ * Real.log (6 / γ) + 9 / γ * L j := by
      field_simp; ring
    simp only [c]; linarith
  have hb0 : 0 ≤ b := le_max_left _ _
  have hbc : c ≤ 9 / 4 + b * γ / 2 := by
    have : 2 / γ * (c - 9 / 4) ≤ b := le_max_right _ _
    have h' : c - 9 / 4 ≤ b * γ / 2 := by
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ γ / 2)
      field_simp at this ⊢; linarith
    linarith
  have h3 : ∀ j, N j ≤ 9 / γ ^ 2 * L j ^ 2 + b * L j + 1 := by
    intro j
    induction j with
    | zero => rw [hN0]; have := hL0 0; have : 0 ≤ 9 / γ ^ 2 * L 0 ^ 2 := by positivity
              nlinarith
    | succ j ih =>
      have hs := hLstep j
      have hl := hL0 j
      have hmono : 9 / γ ^ 2 * (L j + γ / 2) ^ 2 + b * (L j + γ / 2) ≤
          9 / γ ^ 2 * L (j + 1) ^ 2 + b * L (j + 1) := by
        have hsq : (L j + γ / 2) ^ 2 ≤ L (j + 1) ^ 2 := pow_le_pow_left₀ (by linarith) hs 2
        have : 9 / γ ^ 2 * (L j + γ / 2) ^ 2 ≤ 9 / γ ^ 2 * L (j + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        nlinarith
      have hexp : 9 / γ ^ 2 * (L j + γ / 2) ^ 2 + b * (L j + γ / 2) =
          9 / γ ^ 2 * L j ^ 2 + 9 / γ * L j + 9 / 4 + b * L j + b * γ / 2 := by
        field_simp; ring
      have := hN j
      have := h2 j
      linarith
  refine ⟨h1, h2, h3, fun j => ?_⟩
  rw [hJL j, Real.exp_le_exp]
  -- L j ≥ γ √(N j - 1) / 3 - b γ² / 18
  set s := Real.sqrt (N j - 1) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  by_contra hcon
  push_neg at hcon
  have ht : L j + b * γ ^ 2 / 18 < γ * s / 3 := by linarith
  have ht0 : 0 ≤ L j + b * γ ^ 2 / 18 := by have := hL0 j; positivity
  have hs' : 3 * (L j + b * γ ^ 2 / 18) / γ < s := by
    rw [div_lt_iff₀ hγ0]; linarith
  have hspos : 0 < s := lt_of_le_of_lt (by positivity) hs'
  have hN1 : 0 ≤ N j - 1 := by
    by_contra h; push_neg at h; rw [hs, Real.sqrt_eq_zero'.2 h.le] at hspos; exact lt_irrefl _ hspos
  have hsq : s ^ 2 = N j - 1 := Real.sq_sqrt hN1
  have hlt : (3 * (L j + b * γ ^ 2 / 18) / γ) ^ 2 < s ^ 2 :=
    pow_lt_pow_left₀ hs' (by positivity) two_ne_zero
  have hexp : (3 * (L j + b * γ ^ 2 / 18) / γ) ^ 2 =
      9 / γ ^ 2 * L j ^ 2 + b * L j + b ^ 2 * γ ^ 2 / 36 := by
    field_simp; ring
  have := h3 j
  have : 0 ≤ b ^ 2 * γ ^ 2 / 36 := by positivity
  linarith
