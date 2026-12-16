-- Prove2me | solution 1 for GlobalTheory.SecIdeal.ring_alg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:34:41.242693+00:00
-- url     : https://prove2.me/submissions/9e6c2d46-a163-4686-b796-87654e70020e

import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Basic
set_option autoImplicit false

theorem solution {R : Type*} [CommRing R] (A B : R) (μ τ ε : Rˣ) (k N : ℕ) :
    (((μ ^ k * τ⁻¹) ^ N : Rˣ) : R) * A * ((τ : R) * B) ^ N * (((μ * ε)⁻¹ : Rˣ) : R) ^ (k * N) =
      A * B ^ N * ((ε⁻¹ : Rˣ) : R) ^ (k * N) := by
  have hu : (μ ^ k * τ⁻¹) ^ N * τ ^ N * ((μ * ε)⁻¹) ^ (k * N) = (ε⁻¹) ^ (k * N) := by
    rw [← mul_pow, mul_assoc, inv_mul_cancel, mul_one, ← pow_mul, mul_inv, mul_pow,
      ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  rw [mul_pow (τ : R) B]
  calc
    _ = A * B ^ N * (((μ ^ k * τ⁻¹) ^ N * τ ^ N * ((μ * ε)⁻¹) ^ (k * N) : Rˣ) : R) := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]
      ac_rfl
    _ = _ := by rw [hu, Units.val_pow_eq_pow_val]
