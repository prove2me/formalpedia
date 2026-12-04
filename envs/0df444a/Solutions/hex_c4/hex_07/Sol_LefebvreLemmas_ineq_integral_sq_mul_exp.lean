-- Prove2me | solution 1 for LefebvreLemmas.ineq_integral_sq_mul_exp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:45:32.279485+00:00
-- url     : https://prove2.me/submissions/be7bb5ff-da21-4740-b96f-da13461c7b6a

import Mathlib
set_option autoImplicit false
theorem solution : ∫ x in (0 : ℝ)..1, x ^ 2 * Real.exp x = Real.exp 1 - 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) (f := fun x : ℝ => (x ^ 2 - 2 * x + 2) * Real.exp x) (f' := fun x : ℝ => x ^ 2 * Real.exp x) (by
    intro x hx
    convert! ((((hasDerivAt_id x).pow 2).sub ((hasDerivAt_id x).const_mul 2)).add_const 2).mul (Real.hasDerivAt_exp x) using 1 <;> dsimp <;> ring) (by
    exact (by fun_prop : Continuous (fun x : ℝ => x ^ 2 * Real.exp x)).intervalIntegrable _ _)
  rw [h]
  norm_num <;> ring
