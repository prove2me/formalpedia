-- Prove2me | Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
-- name    : complexExponentialSemigroupParameterUniqueV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:49:54.606903+00:00
-- url     : https://prove2.me/theorems/00a422c9-3acb-51b8-9dce-65fa792151e8
-- title:
--   Uniqueness of the complex exponential semigroup rate
-- statement:
--   Two complex exponential rates agreeing for every nonnegative real time are equal.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.TangentCone.Real
open Set
set_option autoImplicit false

theorem complexExponentialSemigroupParameterUniqueV1
    (a b : ℂ)
    (h : ∀ t : ℝ, 0 ≤ t → Complex.exp (-(↑t:ℂ) * a) = Complex.exp (-(↑t:ℂ) * b)) :
    a = b := by sorry
