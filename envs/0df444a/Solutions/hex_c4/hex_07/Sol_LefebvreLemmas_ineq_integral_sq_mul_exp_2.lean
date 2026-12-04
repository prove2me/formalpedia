-- Prove2me | solution 2 for LefebvreLemmas.ineq_integral_sq_mul_exp
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:46:45.671602+00:00
-- url     : https://prove2.me/submissions/2e72f700-2a3c-4143-ab09-d20db222648a

import Mathlib

set_option autoImplicit false

theorem solution : ∫ x in (0 : ℝ)..1, x ^ 2 * Real.exp x = Real.exp 1 - 2 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => (x ^ 2 - 2 * x + 2) * Real.exp x) (x ^ 2 * Real.exp x) x := by
    intro x _
    have := ((((hasDerivAt_pow 2 x).sub ((hasDerivAt_id' x).const_mul 2)).add_const 2).mul
      (Real.hasDerivAt_exp x))
    exact this.congr_deriv (by simp only [Pi.sub_apply]; push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num
