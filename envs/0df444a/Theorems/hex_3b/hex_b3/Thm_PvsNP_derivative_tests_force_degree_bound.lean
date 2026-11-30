-- Prove2me | Theorems.hex_3b.hex_b3.Thm_PvsNP_derivative_tests_force_degree_bound
-- name    : PvsNP.derivative_tests_force_degree_bound
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T20:14:59.63428+00:00
-- url     : https://prove2.me/theorems/3bb388c9-6903-5a02-b240-cf5d70871e41
-- title:
--   Vanishing local Boolean subcube sums forces higher coefficients to vanish
-- statement:
--   Suppose a function on finite Boolean supports has sum zero on each translated coordinate subcube of dimension r plus one. For every support with size larger than r, the sum of the function on all sub-supports is zero. In characteristic two these sums are its Boolean algebraic normal form coefficients.
-- source:
--   Compact derivative check for the degree promise without enumerating the low Boolean cube.

import Mathlib

theorem PvsNP.derivative_tests_force_degree_bound {I R : Type*} [DecidableEq I] [AddCommMonoid R]
    (f : Finset I → R) (degree : ℕ)
    (localTests : ∀ directions point : Finset I, directions.card = degree+1 →
      Disjoint point directions → (∑ offset ∈ directions.powerset, f (point ∪ offset)) = 0) :
    ∀ term : Finset I, degree < term.card → (∑ x ∈ term.powerset, f x) = 0 := by sorry
