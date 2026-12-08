-- Prove2me | solution 1 for AHU.FFT.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @Zehao Jin
-- created : 2026-12-08T19:08:40.230487+00:00
-- url     : https://prove2.me/submissions/2942549e-e407-474c-b595-4b6eb3ffc101

import Mathlib

namespace AHUFFTLemma73Aux

open Polynomial

theorem main {R : Type*} [CommRing R] (t : ℕ) (a : ℕ → R) (c : R) :
    (∑ j ∈ Finset.range (2 * t), C (a j) * X ^ j) %ₘ (X ^ t - C c) =
      ∑ j ∈ Finset.range t, C (a j + c * a (j + t)) * X ^ j := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  nontriviality R
  have hmon : (X ^ t - C c : R[X]).Monic := monic_X_pow_sub_C c ht.ne'
  set q : R[X] := ∑ j ∈ Finset.range t, C (a (j + t)) * X ^ j
  refine (div_modByMonic_unique q _ hmon ⟨?_, ?_⟩).2
  · rw [two_mul, Finset.sum_range_add]
    simp only [q, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [C_add, C_mul, pow_add]
    rw [add_comm t j]
    ring
  · rw [degree_X_pow_sub_C ht]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro j hj
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast Finset.mem_range.mp hj

end AHUFFTLemma73Aux

open Polynomial in
theorem solution {R : Type*} [CommRing R] (t : ℕ) (a : ℕ → R) (c : R) :
    (∑ j ∈ Finset.range (2 * t), C (a j) * X ^ j) %ₘ (X ^ t - C c) =
      ∑ j ∈ Finset.range t, C (a j + c * a (j + t)) * X ^ j :=
  AHUFFTLemma73Aux.main t a c
