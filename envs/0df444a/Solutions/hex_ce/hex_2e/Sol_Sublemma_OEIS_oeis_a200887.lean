-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a200887
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:32:56.278707+00:00
-- url     : https://prove2.me/submissions/9c3ba8b2-3ab7-4a9c-a44f-7484ea58e57f

import Mathlib
import Definitions.hex_05.hex_5c.Def_Sublemma_Rem_oeis_a200887

set_option autoImplicit false

open Problem
open PowerSeries

open Problem Finset PowerSeries

theorem L (n : ℕ) (b : Fin (n+1)) (c : ℚ) : ∑ q, (if q < b then c else 0) = b * c := by
  simp [sum_ite, filter_gt_eq_Iio]

theorem S (n : ℕ) : ∑ x : Fin (n+1), (x:ℚ) * x = n * (n+1) * (2*n+1) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℚ) * i)]
  induction n <;> simp_all [sum_range_succ]; ring

theorem F (n : ℕ) : (a n : ℚ) = (1 + n) ^ 2 * (3 + 5 * n + n ^ 2) / 3 := by
  rw [a, natCast_card_filter, ← Equiv.sum_comp ⟨fun p : Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1) =>
    ![p.2.1, p.1, p.2.2.1, p.2.2.2], fun x => (x 1, x 0, x 2, x 3), fun _ => rfl,
    fun x => by ext i; fin_cases i <;> rfl⟩, sum_congr rfl fun p _ => show _ = 1 -
    (if p.2.1 < p.1 ∧ p.2.2.1 < p.1 then (1:ℚ) else 0) - if p.1 < p.2.2.1 ∧ p.2.2.2 < p.2.2.1 then 1 else 0 by
    obtain ⟨b, a, c, d⟩ := p
    show (if NoPeak ![a,b,c,d] then _ else _) = _
    by_cases h : a < b ∧ c < b <;> by_cases h' : b < c ∧ d < c <;> simp [NoPeak, h, h']
    exact lt_asymm h.2 h'.1]
  simp [Fintype.sum_prod_type, ite_and, sum_ite_irrel, sum_sub_distrib, -sum_boole, L, sum_comm]
  rw [← mul_sum, sum_comm]
  simp [L, mul_left_comm _ ((n:ℚ)+1), ← mul_sum, S]
  ring

theorem solution :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 5 : PowerSeries ℚ) =
        X * (12 - 9 * X + 9 * X ^ 2 - 5 * X ^ 3 + X ^ 4)) ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (1 + n) ^ 2 * (3 + 5 * n + n ^ 2) / 3) ∧
    (∀ n : ℕ, 5 < n →
      (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)) := by
  refine ⟨?_, fun n _ => F n, fun n _ => ?_⟩
  · rw [show ((1 - X) ^ 5 : PowerSeries ℚ) = 1 - C 5 * X + C 10 * X^2 - C 10 * X^3 + C 5 * X^4 - X^5 by
      simp only [map_ofNat]; ring, show (X * (12 - 9 * X + 9 * X ^ 2 - 5 * X ^ 3 + X ^ 4) : PowerSeries ℚ) =
      C 12 * X - C 9 * X^2 + C 9 * X^3 - C 5 * X^4 + X^5 by simp only [map_ofNat]; ring]
    ext k
    rcases k with _|_|_|_|_|_|k <;> simp [mul_sub, mul_add, mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, F] <;> ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    qify
    simp [F]
    ring
