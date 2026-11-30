-- Prove2me | solution 1 for RecoveryStorage3SUM.Certified.fft_fold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:13:02.719264+00:00
-- url     : https://prove2.me/submissions/e3478867-3226-42b6-ab1e-27df102f2093

import Mathlib

set_option autoImplicit false

open Polynomial

theorem solution (p r : ℕ) (hr : r < p) (S T : ℕ → ℤ) :
    ((∑ u ∈ Finset.range p, C (S u) * X ^ u) * (∑ v ∈ Finset.range p, C (T v) * X ^ v)).coeff r +
      ((∑ u ∈ Finset.range p, C (S u) * X ^ u) * (∑ v ∈ Finset.range p, C (T v) * X ^ v)).coeff (r + p) =
      ∑ u ∈ Finset.range p, S u * T ((r + p - u) % p) := by
  have hprod : (∑ u ∈ Finset.range p, C (S u) * X ^ u) * (∑ v ∈ Finset.range p, C (T v) * X ^ v) =
      ∑ u ∈ Finset.range p, ∑ v ∈ Finset.range p, C (S u * T v) * X ^ (u + v) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    rw [C_mul, pow_add]; ring
  rw [hprod, finset_sum_coeff, finset_sum_coeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  have hu' : u < p := Finset.mem_range.mp hu
  simp only [finset_sum_coeff, coeff_C_mul_X_pow]
  rw [← Finset.sum_add_distrib]
  set v0 := if u ≤ r then r - u else r + p - u with hv0
  have hv0lt : v0 < p := by rw [hv0]; split_ifs <;> omega
  have hmod : (r + p - u) % p = v0 := by
    rw [hv0]; split_ifs with h
    · rw [show r + p - u = (r - u) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod, Finset.sum_eq_single v0]
  · by_cases h : u ≤ r
    · have e1 : v0 = r - u := by rw [hv0, if_pos h]
      rw [e1, if_pos (by omega : r = u + (r - u)), if_neg (by omega : ¬ r + p = u + (r - u)), add_zero]
    · have e1 : v0 = r + p - u := by rw [hv0, if_neg h]
      rw [e1, if_neg (by omega : ¬ r = u + (r + p - u)), if_pos (by omega : r + p = u + (r + p - u)),
        zero_add]
  · intro v hv hne
    have hv' : v < p := Finset.mem_range.mp hv
    rw [if_neg, if_neg, add_zero]
    · intro h; apply hne; rw [hv0]; split_ifs <;> omega
    · intro h; apply hne; rw [hv0]; split_ifs <;> omega
  · intro h; exact absurd (Finset.mem_range.mpr hv0lt) h
