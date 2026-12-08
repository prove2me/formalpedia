-- Prove2me | Theorems.hex_03.hex_06.Thm_LoeffenRenaud2010_Bridges_uniform_secant_error_of_lipschitz_derivative
-- name    : LoeffenRenaud2010.Bridges.uniform_secant_error_of_lipschitz_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:50:47.411749+00:00
-- url     : https://prove2.me/theorems/0306ad95-cea5-5e4d-9acc-38412ae92ac6
-- title:
--   A Lipschitz derivative uniformly controls secant errors
-- statement:
--   Apply the mean-value theorem between the endpoints and bound the intermediate derivative by the endpoint derivative.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.uniform_secant_error_of_lipschitz_derivative (f : ℝ → ℝ) (a b M : ℝ) (hM : 0 ≤ M)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hLip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |deriv f x-deriv f y| ≤ M*|x-y|)
    (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : y ≠ x) :
    |slope f x y-deriv f x| ≤ M*|y-x| := by
  sorry
