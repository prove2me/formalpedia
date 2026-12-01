-- Prove2me | Theorems.hex_16.hex_b3.Thm_Kyprianou_Ch06_WorkerC_sumRangeOneV2
-- name    : Kyprianou.Ch06.WorkerC.sumRangeOneV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:52:04.467939+00:00
-- url     : https://prove2.me/theorems/16b3d1fa-2937-5c4a-b41e-83fb9c039144
-- title:
--   Singleton range sum
-- statement:
--   Sum over range(0+1) is f 0; base case for marked sums L_t over range(N_t+1).
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; marked sum base.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.sumRangeOneV2
    (f : Nat → Real) : ∑ i ∈ Finset.range (0 + 1), f i = f 0 := by sorry
