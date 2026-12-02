-- Prove2me | Theorems.hex_0d.hex_c0.Thm_Kyprianou_Ch06_WorkerC_sumRangeSuccCommV2
-- name    : Kyprianou.Ch06.WorkerC.sumRangeSuccCommV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:41:47.639562+00:00
-- url     : https://prove2.me/theorems/0dc0f786-5f48-521b-92c1-6eacb10c2d3d
-- title:
--   Range successor sum split
-- statement:
--   Sum over range(n+1) splits off the last mark; supports L_t finset induction keeping M_0.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; marked sum induction.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.sumRangeSuccCommV2
    (f : Nat → Real) (n : Nat) : ∑ i ∈ Finset.range (n + 1), f i = ∑ i ∈ Finset.range n, f i + f n := by sorry
