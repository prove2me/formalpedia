-- Prove2me | Theorems.hex_07.hex_1a.Thm_PvsNP_nilpotent_parameter_uses_only_low_trajectory_coefficients
-- name    : PvsNP.nilpotent_parameter_uses_only_low_trajectory_coefficients
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:48:34.105228+00:00
-- url     : https://prove2.me/theorems/071a537f-c52c-5cb6-be94-f24bc474bc6a
-- title:
--   A nilpotent parameter makes low trajectory coefficients sufficient
-- statement:
--   A state evolution applies a linear part and a polynomial source multiplied by a nilpotent parameter. Lift the parameter to a formal variable while keeping the linear part compatible with specialization. At every time and site the original value is the sum of the orders below the vanishing power, weighted by the corresponding powers of the parameter.
-- source:
--   Exact native-clock summaries and bounded algebraic response

import Mathlib

set_option autoImplicit false

open Polynomial

theorem PvsNP.nilpotent_parameter_uses_only_low_trajectory_coefficients {R ι κ : Type} [CommRing R]
    (linear : (ι → R) →+ (ι → R)) (lift : (ι → R[X]) →+ (ι → R[X]))
    (initial : ι → R) (polynomial : ℕ → ι → MvPolynomial κ R)
    (neighbor : ι → κ → ι) (value : R) (depth : ℕ) (vanishes : value ^ depth = 0)
    (commutes : ∀ u i, (lift u i).eval value =
      linear (fun a => (u a).eval value) i)
    (actual : ℕ → ι → R) (formal : ℕ → ι → R[X])
    (actual_initial : ∀ i, actual 0 i = initial i)
    (formal_initial : ∀ i, formal 0 i = C (initial i))
    (actual_step : ∀ time i, actual (time + 1) i =
      linear (actual time) i + value * (polynomial time i).eval (fun k => actual time (neighbor i k)))
    (formal_step : ∀ time i, formal (time + 1) i =
      lift (formal time) i + X * (polynomial time i).eval₂ C (fun k => formal time (neighbor i k))) :
    ∀ time i, actual time i = ∑ j ∈ Finset.range depth, (formal time i).coeff j * value ^ j := by sorry
