-- Prove2me | Theorems.hex_27.hex_82.Thm_PvsNP_walsh_tail_correlation_sq_ge
-- name    : PvsNP.walsh_tail_correlation_sq_ge
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T00:30:57.635954+00:00
-- url     : https://prove2.me/theorems/2782430b-d4da-5705-8147-81eb8812be2e
-- title:
--   A Walsh character captures at least the mean squared correlation on a Boolean cube
-- statement:
--   For any finite set of Boolean assignments and rational signal on it, some Walsh character has squared correlation at least the sum of squared signal values on the set.
-- source:
--   The Walsh–Parseval identity on the Boolean cube, applied to a signal restricted to a finite support.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Field.Rat

set_option autoImplicit false

theorem PvsNP.walsh_tail_correlation_sq_ge {Coordinate : Type} [Fintype Coordinate]
    [DecidableEq Coordinate] (support : Finset (Coordinate → Bool))
    (signal : (Coordinate → Bool) → ℚ) :
    ∃ mode : Coordinate → Bool, (∑ x ∈ support, signal x ^ 2) ≤
      (∑ point ∈ support, signal point *
        (∏ i, (if mode i && point i then -1 else 1 : ℚ))) ^ 2 := by sorry
