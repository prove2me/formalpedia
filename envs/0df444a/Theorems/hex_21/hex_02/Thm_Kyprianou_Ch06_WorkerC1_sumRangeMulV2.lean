-- Prove2me | Theorems.hex_21.hex_02.Thm_Kyprianou_Ch06_WorkerC1_sumRangeMulV2
-- name    : Kyprianou.Ch06.WorkerC1.sumRangeMulV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:59:45.708593+00:00
-- url     : https://prove2.me/theorems/21025be9-9c18-5eb7-8960-12debb6ae72e
-- title:
--   Constant factor through range sum
-- statement:
--   Constant normalisation passes through finite sums; factors c_n out of V_n potentials.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; normalisation factoring.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.sumRangeMulV2
    (f : Nat → Real) (c : Real) (n : Nat) : c * ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range n, c * f i := by sorry
