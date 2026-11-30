-- Prove2me | solution 2 for FamousTheorems.exists_infinite_primes
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T07:08:30.782203+00:00
-- url     : https://prove2.me/submissions/1c0d0053-f40d-487e-8375-936c572ebde0

import Mathlib
import Theorems.hex_4c.hex_9e.Thm_GRH_balanced_moebius_product_coefficients_on_rough_multiples
import Theorems.hex_cd.hex_32.Thm_GRH_logarithmic_lower_bound_on_the_balanced_moebius_mass_cancelled_by_dilation

open Finset Filter GRH.BalancedMoebius GRH.RoughMoebiusPairs

theorem solution : ∀ n : ℕ, ∃ p, n ≤ p ∧ Nat.Prime p := by
  classical
  intro n
  have hmass :=
    GRH.logarithmic_lower_bound_on_the_balanced_moebius_mass_cancelled_by_dilation.2.1
      1 2 Nat.prime_two
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp hmass
  let u := max U (max (n*n) 1)
  have hu : 0 < u := lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_right (n*n) 1).trans (le_max_right U _))
  have hsqrt : n ≤ u.sqrt :=
    Nat.le_sqrt.mpr ((le_max_left (n*n) 1).trans (le_max_right U _))
  have hlo := hU u (le_max_left U _) (1 : (ZMod 1)ˣ)
  obtain ⟨x, hx, hterm⟩ : ∃ x ∈ bases 2 u.sqrt (u^2),
      term ((1 : (ZMod 1)ˣ) : ZMod 1) u.sqrt x ≠ 0 := by
    by_contra h
    have hz : mass ((1 : (ZMod 1)ˣ) : ZMod 1) 2 u.sqrt (u^2) = 0 := by
      unfold mass
      apply Finset.sum_eq_zero
      intro x hx
      have hzero : term ((1 : (ZMod 1)ˣ) : ZMod 1) u.sqrt x = 0 := by
        by_contra hn
        exact h ⟨x,hx,hn⟩
      rw [hzero,abs_zero]
    rw [hz,mul_zero] at hlo
    exact (not_le_of_gt (pow_pos (by exact_mod_cast hu : 0 < (u:ℝ)) 2)) hlo
  have hxV := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1
  obtain ⟨_, _, b, hb, hcop, hrough, hrad, _⟩ := (Finset.mem_filter.mp hx).2
  let r := x/b
  have hproduct : b*r=x := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)
  have hrough' : rough u.sqrt r := hrough
  have hbig : u.sqrt < b*r := by rw [hproduct]; exact hxV
  have hcoef := GRH.balanced_moebius_product_coefficients_on_rough_multiples.2.1
    u.sqrt b r (Nat.pos_of_mem_divisors hb).ne' hrough' hcop hrad hbig
  have hr : r ≠ 1 := by
    intro hone
    have hbV : u.sqrt < b := by simpa only [hone,mul_one] using hbig
    have hsf : ¬ Squarefree b := by
      intro h
      have heq : rad b=b := Nat.prod_primeFactors_of_squarefree h
      rw [heq] at hrad
      exact (not_le_of_gt hbV) hrad
    have hmu : mu b=0 := by
      simp [mu,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    rw [hproduct,hmu,zero_mul] at hcoef
    exact hterm (by simp [term,hcoef])
  refine ⟨r.minFac, hsqrt.trans (hrough' _ (Nat.minFac_prime hr) (Nat.minFac_dvd r)).le, ?_⟩
  exact Nat.minFac_prime hr
