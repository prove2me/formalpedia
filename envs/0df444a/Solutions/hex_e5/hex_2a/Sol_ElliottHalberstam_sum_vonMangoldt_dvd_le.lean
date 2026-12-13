-- Prove2me | solution 1 for ElliottHalberstam.sum_vonMangoldt_dvd_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:12:02.021138+00:00
-- url     : https://prove2.me/submissions/feeffc7c-333d-444d-b362-429e2596bcbe

import Mathlib

open Finset ArithmeticFunction
theorem solution {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ Ioc 0 N with p ∣ n, Λ n ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set K := Nat.log p N with hK
  have hpK : p ^ K ≤ N := Nat.pow_log_le_self p hN.ne'
  calc ∑ n ∈ Ioc 0 N with p ∣ n, Λ n
      ≤ ∑ n ∈ (p ^ K).divisors, Λ n := by
        rw [← sum_filter_ne_zero (s := (Ioc 0 N).filter (p ∣ ·))]
        refine sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun _ _ _ ↦ vonMangoldt_nonneg
        obtain ⟨hn, hΛ⟩ := mem_filter.1 hn
        have hn' := mem_filter.1 hn
        have hnN := (mem_Ioc.1 hn'.1).2
        have hpp : IsPrimePow n := vonMangoldt_ne_zero_iff.1 hΛ
        obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
        have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow hn'.2)
        subst hpr
        have hkK : k ≤ K := Nat.le_log_of_pow_le hp.one_lt hnN
        exact Nat.mem_divisors.2 ⟨pow_dvd_pow p hkK, (pow_pos hp.pos K).ne'⟩
    _ = Real.log ((p ^ K : ℕ) : ℝ) := vonMangoldt_sum
    _ ≤ Real.log N :=
        Real.log_le_log (by exact_mod_cast pow_pos hp.pos K) (by exact_mod_cast hpK)
