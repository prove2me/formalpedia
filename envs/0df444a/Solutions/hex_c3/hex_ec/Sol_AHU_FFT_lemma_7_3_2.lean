-- Prove2me | solution 2 for AHU.FFT.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:26:13.243596+00:00
-- url     : https://prove2.me/submissions/007ce590-6d33-4ba1-b7d6-54b00aec6845

import Mathlib

set_option autoImplicit false

open Polynomial Finset

theorem solution {R : Type*} [CommRing R] (t : ℕ) (a : ℕ → R) (c : R) :
    (∑ j ∈ Finset.range (2 * t), C (a j) * X ^ j) %ₘ (X ^ t - C c) =
      ∑ j ∈ Finset.range t, C (a j + c * a (j + t)) * X ^ j := by
  classical
  rcases subsingleton_or_nontrivial R with htriv | hnontriv
  · have h1 : (∑ j ∈ Finset.range (2 * t), C (a j) * X ^ j : R[X]) = 0 := Subsingleton.elim _ 0
    have h2 : (∑ j ∈ Finset.range t, C (a j + c * a (j + t)) * X ^ j : R[X]) = 0 := Subsingleton.elim _ 0
    rw [h1, h2, zero_modByMonic]
  by_cases ht : t = 0
  · subst ht
    simp
  · -- abbreviations
    set q : R[X] := X ^ t - C c with hq
    set r : R[X] := ∑ j ∈ Finset.range t, C (a j + c * a (j + t)) * X ^ j with hr
    set s : R[X] := ∑ j ∈ Finset.range t, C (a (j + t)) * X ^ j with hs
    have hsplit : (∑ j ∈ Finset.range (2 * t), C (a j) * X ^ j) =
        (∑ j ∈ Finset.range t, C (a j) * X ^ j) +
          (∑ j ∈ Finset.range t, C (a (j + t)) * X ^ (j + t)) := by
      rw [show (2 * t) = t + t by ring, Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [add_comm t j]
    have hxt : ∀ j : ℕ, X ^ (j + t) = (X ^ t - C c) * X ^ j + C c * X ^ j := by
      intro j
      rw [pow_add]
      ring
    have hsecond : (∑ j ∈ Finset.range t, C (a (j + t)) * X ^ (j + t)) =
        q * s + ∑ j ∈ Finset.range t, C (c * a (j + t)) * X ^ j := by
      have hterm : ∀ j ∈ Finset.range t, C (a (j + t)) * X ^ (j + t) =
          (X ^ t - C c) * (C (a (j + t)) * X ^ j) + C (c * a (j + t)) * X ^ j := by
        intro j _
        rw [hxt j]
        have hcc : C (a (j + t)) * C c = C (c * a (j + t)) := by
          rw [← map_mul]
          congr 1
          ring
        calc C (a (j + t)) * ((X ^ t - C c) * X ^ j + C c * X ^ j)
            = (X ^ t - C c) * (C (a (j + t)) * X ^ j) + C (a (j + t)) * (C c * X ^ j) := by ring
          _ = (X ^ t - C c) * (C (a (j + t)) * X ^ j) + C (c * a (j + t)) * X ^ j := by
              congr 1
              rw [← mul_assoc, hcc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdecomp : r + q * s = (∑ j ∈ Finset.range (2 * t), C (a j) * X ^ j) := by
      rw [hsplit, hsecond, hr]
      have hsum : (∑ j ∈ Finset.range t, C (a j) * X ^ j) +
          (∑ j ∈ Finset.range t, C (c * a (j + t)) * X ^ j) =
          ∑ j ∈ Finset.range t, C (a j + c * a (j + t)) * X ^ j := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_add, add_mul]
      rw [← hsum]
      abel
    have hdeg_r : r.degree < q.degree := by
      have hqdeg : q.degree = (t : WithBot ℕ) := degree_X_pow_sub_C (Nat.pos_of_ne_zero ht) c
      rw [hqdeg, hr, degree_lt_iff_coeff_zero]
      intro m hm
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j hj
      have hj' : j < t := Finset.mem_range.mp hj
      have hmj : m ≠ j := by omega
      rw [coeff_C_mul_X_pow, if_neg hmj]
    have hmonic : q.Monic := monic_X_pow_sub_C c ht
    exact (div_modByMonic_unique s r hmonic ⟨hdecomp, hdeg_r⟩).2
