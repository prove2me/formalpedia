-- Prove2me | solution 1 for LefebvreLemmas.alg_cyclotomic_three_dvd_sum
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:40:39.556938+00:00
-- url     : https://prove2.me/submissions/b776e52f-5292-491e-8624-8e746bbe921e

import Mathlib

set_option autoImplicit false

theorem solution {R : Type*} [CommRing R] (a b c : ℕ) :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial R) ∣
      Polynomial.X ^ (3 * a) + Polynomial.X ^ (3 * b + 1) + Polynomial.X ^ (3 * c + 2) := by
  open Polynomial in
  have h3 : (X ^ 2 + X + 1 : R[X]) ∣ X ^ 3 - 1 := ⟨X - 1, by ring⟩
  open Polynomial in
  have hp : ∀ m : ℕ, (X ^ 2 + X + 1 : R[X]) ∣ X ^ (3 * m) - 1 := fun m => by
    refine h3.trans ?_
    have h := sub_dvd_pow_sub_pow (X ^ 3 : R[X]) 1 m
    rwa [one_pow, ← pow_mul] at h
  open Polynomial in
  have e : (X ^ (3 * a) + X ^ (3 * b + 1) + X ^ (3 * c + 2) : R[X])
      = (X ^ (3 * a) - 1) + X * (X ^ (3 * b) - 1) + X ^ 2 * (X ^ (3 * c) - 1)
        + (X ^ 2 + X + 1) := by ring
  rw [e]
  exact dvd_add (dvd_add (dvd_add (hp a) (dvd_mul_of_dvd_right (hp b) _))
    (dvd_mul_of_dvd_right (hp c) _)) dvd_rfl
