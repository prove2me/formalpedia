-- Prove2me | Theorems.hex_31.hex_c8.Thm_Kyprianou_Ch05_countableHitTailClockZeroV1
-- name    : Kyprianou.Ch05.countableHitTailClockZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:33:41.96746+00:00
-- url     : https://prove2.me/theorems/31c89ce4-7b16-5d1b-9e71-09e8dbd8d425
-- title:
--   A countable family of strictly positive clocks with infimum zero retains infimum zero after removing any finite initial segment.
-- statement:
--   A countable family of strictly positive clocks with infimum zero retains infimum zero after removing any finite initial segment.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971), Theorem 3

import Mathlib.Data.ENNReal.Operations
import Mathlib.Order.CompleteLattice.Lemmas
open Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.countableHitTailClockZeroV1 (T : ℕ → ℝ≥0∞) (hpos : ∀ n, 0 < T n)
    (hzero : (⨅ n, T n) = 0) (k : ℕ) :
    (⨅ n : ℕ, T (k + n)) = 0 := by sorry
