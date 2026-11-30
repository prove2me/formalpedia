-- Prove2me | Theorems.hex_1e.hex_50.Thm_PvsNP_second_moment_cube_le_first_sq_mul_fourth
-- name    : PvsNP.second_moment_cube_le_first_sq_mul_fourth
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T23:59:27.219255+00:00
-- url     : https://prove2.me/theorems/1e50de7f-9dac-4b27-8e8f-e63bfbbef91e
-- title:
--   The cube of the second weighted moment is bounded by the first and fourth moments
-- statement:
--   For finitely many nonnegative values with nonnegative weights, the cube of the weighted second moment is at most the square of the weighted first moment times the weighted fourth moment.
-- source:
--   Moment inequality for square-root approximation of unobserved labels.

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem PvsNP.second_moment_cube_le_first_sq_mul_fourth {Sample : Type*} (samples : Finset Sample)
    (mass value : Sample → ℝ) (massNonneg : ∀ j ∈ samples, 0 ≤ mass j)
    (valueNonneg : ∀ j ∈ samples, 0 ≤ value j) :
    (∑ j ∈ samples, mass j * value j ^ 2) ^ 3 ≤
      (∑ j ∈ samples, mass j * value j) ^ 2 * ∑ j ∈ samples, mass j * value j ^ 4 := by sorry
