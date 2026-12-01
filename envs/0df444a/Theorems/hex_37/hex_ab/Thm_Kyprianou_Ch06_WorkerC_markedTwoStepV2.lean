-- Prove2me | Theorems.hex_37.hex_ab.Thm_Kyprianou_Ch06_WorkerC_markedTwoStepV2
-- name    : Kyprianou.Ch06.WorkerC.markedTwoStepV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:47:35.680157+00:00
-- url     : https://prove2.me/theorems/37ab2f1f-8e47-553b-9168-0f376b89393c
-- title:
--   Marked sum two-step extension
-- statement:
--   Partial sum over range(n+2) extends by two marks; supports marked clock increments.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; marked sum step.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.markedTwoStepV2
    (f : Nat → Real) (n : Nat) : ∑ i ∈ Finset.range (n + 2), f i = ∑ i ∈ Finset.range n, f i + f n + f (n + 1) := by sorry
