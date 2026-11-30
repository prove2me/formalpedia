-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.space_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:50:02.204133+00:00
-- url     : https://prove2.me/submissions/81286fd8-169b-409a-9140-168512f95518

import Mathlib

set_option autoImplicit false

theorem solution (L : ℕ) (p T : ℝ) (hp : 0 ≤ p) (hT : 0 < T) (D : Fin L → ℝ)
    (hD : ∀ i, 0 ≤ D i) :
    ∑ i, (Real.sqrt (p * D i / T) + p / Real.sqrt T) ≤
      Real.sqrt (L * p * (∑ i, D i) / T) + L * p / Real.sqrt T := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hx : ∀ i, 0 ≤ p * D i / T := fun i => div_nonneg (mul_nonneg hp (hD i)) hT.le
  have hcs : (∑ i, Real.sqrt (p * D i / T)) ^ 2 ≤ (L : ℝ) * ∑ i, p * D i / T := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin L => (1 : ℝ))
      (fun i => Real.sqrt (p * D i / T))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    calc (∑ i, Real.sqrt (p * D i / T)) ^ 2 ≤ (L : ℝ) * ∑ i, Real.sqrt (p * D i / T) ^ 2 := h
      _ = (L : ℝ) * ∑ i, p * D i / T := by
        congr 1; refine Finset.sum_congr rfl (fun i _ => Real.sq_sqrt (hx i))
  have hsum : (∑ i, p * D i / T) = p * (∑ i, D i) / T := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
  have hle : ∑ i, Real.sqrt (p * D i / T) ≤ Real.sqrt (L * p * (∑ i, D i) / T) := by
    apply Real.le_sqrt_of_sq_le
    calc (∑ i, Real.sqrt (p * D i / T)) ^ 2 ≤ (L : ℝ) * ∑ i, p * D i / T := hcs
      _ = L * p * (∑ i, D i) / T := by rw [hsum]; ring
  have : (L : ℝ) * (p / Real.sqrt T) = L * p / Real.sqrt T := by ring
  linarith
