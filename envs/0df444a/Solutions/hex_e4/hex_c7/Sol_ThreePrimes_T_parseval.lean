-- Prove2me | solution 1 for ThreePrimes.T_parseval
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:23:07.010224+00:00
-- url     : https://prove2.me/submissions/e23d29e3-f286-4308-be3e-8e9a0d08e242

import Mathlib
import Definitions.hex_68.hex_6b.Def_TP_ThreePrimes_CircleShift
import Theorems.hex_36.hex_72.Thm_ThreePrimes_sum_e_int_mul_div
import Theorems.hex_ed.hex_7f.Thm_ThreePrimes_dvd_iff_eq_zero_of_abs_lt

section
open Finset Complex ArithmeticFunction

namespace ThreePrimes

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ofReal_add]
  rw [← Complex.exp_add]
  ring_nf

theorem e_zero : e 0 = 1 := by simp [e]

theorem e_neg (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  simp only [e, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, ofReal_neg]
  ring

end ThreePrimes
end

open Finset ArithmeticFunction ElliottHalberstam
open ThreePrimes
theorem solution {N M : ℕ} (hM : N < M) (θ : ℝ) :
    ∑ j ∈ range M, ‖T N (j / M - θ)‖ ^ 2 = M * N := by
  have hM0 : 0 < M := by omega
  apply Complex.ofReal_injective
  push_cast
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [← Complex.ofReal_pow, hsq]
  have hT : ∀ j : ℕ, T N (j / M - θ) * (starRingEnd ℂ) (T N (j / M - θ)) =
      ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N,
        e (((m - n : ℤ) : ℝ) * j / M) * e (-(((m - n : ℤ) : ℝ) * θ)) := by
    intro j
    simp only [T, map_sum, sum_mul_sum]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
    rw [← e_neg, ← e_add, ← e_add]
    congr 1
    push_cast
    ring
  simp_rw [hT]
  rw [sum_comm]
  simp_rw [sum_comm (s := range M) (γ := ℕ)]
  simp_rw [← sum_mul]
  have hinner : ∀ m ∈ Ioc 0 N, ∀ n ∈ Ioc 0 N,
      (∑ j ∈ range M, e (((m - n : ℤ) : ℝ) * j / M)) * e (-(((m - n : ℤ) : ℝ) * θ)) =
        if n = m then (M : ℂ) else 0 := by
    intro m hm n hn
    simp only [mem_Ioc] at hm hn
    rw [sum_e_int_mul_div hM0 (m - n : ℤ)]
    have habs : |((m : ℤ) - n)| < M := by
      rw [abs_lt]
      constructor <;> omega
    by_cases h : n = m
    · subst h
      simp [e_zero]
    · have : ¬ (M : ℤ) ∣ (m : ℤ) - n := by
        rw [dvd_iff_eq_zero_of_abs_lt habs]; omega
      simp [this, h]
  rw [sum_congr rfl fun m hm ↦ sum_congr rfl fun n hn ↦ hinner m hm n hn]
  simp only [sum_ite_eq']
  rw [sum_congr rfl fun m hm ↦ if_pos hm]
  simp [mul_comm]
