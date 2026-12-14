-- Prove2me | solution 1 for SpikedWishart.Separated.eq_287_295
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:28.333124+00:00
-- url     : https://prove2.me/submissions/691badba-0b73-46d5-a219-9ca80801a737

import Mathlib
import Definitions.hex_ff.hex_48.Def_SpikedWishart_Separated_GUE

open Polynomial SpikedWishart.Separated

theorem solution :
    (∀ (k : ℕ), 1 ≤ k → ∀ y : ℝ, deriv (p k) y = Real.sqrt k * p (k - 1) y) ∧
    (∀ (k : ℕ) (y : ℝ), deriv (deriv (p k)) y - y * deriv (p k) y + k * p k y = 0) := by
  -- Differentiate the Hermite recurrence in the polynomial ring.
  have shift (n : ℕ) : derivative (hermite (n + 1)) = ↑(n + 1) * hermite n := by
    induction n with
    | zero => rw [hermite_one, derivative_X, hermite_zero, C_1, Nat.cast_one, one_mul]
    | succ n ih =>
      rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih,
        derivative_natCast_mul, hermite_succ n, Nat.cast_succ (n + 1)]
      ring
  have dp (k : ℕ) : deriv (p k) = fun y : ℝ =>
      aeval y (derivative (hermite k)) / ((2 * Real.pi) ^ (1 / 4 : ℝ) * Real.sqrt k.factorial) := by
    funext y
    unfold p
    rw [deriv_div_const, Polynomial.deriv_aeval]
  constructor
  · have normalize (n a b c : ℝ) :
        n * a / (b * (Real.sqrt n * c)) = Real.sqrt n * (a / (b * c)) := by
      rw [mul_left_comm b, div_mul_eq_div_div, mul_div_right_comm, Real.div_sqrt, mul_div_assoc]
    rintro (_ | n) hk y
    · exact (Nat.not_succ_le_zero _ hk).elim
    simp only [dp, shift, map_mul, map_natCast, Nat.succ_sub_one]
    rw [p, Nat.factorial_succ,
      Nat.cast_mul, Real.sqrt_mul (by positivity), normalize]
  · intro k y
    -- Comparing the differentiated recurrence with the shift gives the ODE at all degrees.
    have ode : derivative (derivative (hermite k)) - X * derivative (hermite k) +
        (k : Polynomial ℤ) * hermite k = 0 := by
      have h := shift k
      rw [hermite_succ k, derivative_sub, derivative_mul, derivative_X, Nat.cast_succ] at h
      linear_combination -h
    have he := congrArg (fun q : Polynomial ℤ => aeval y q) ode
    simp only [map_add, map_sub, map_mul, aeval_X, map_natCast, map_zero] at he
    simp only [dp, deriv_div_const, Polynomial.deriv_aeval]
    rw [p, ← mul_div_assoc, ← sub_div,
      ← mul_div_assoc, ← add_div, he, zero_div]
