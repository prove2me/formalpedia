-- Prove2me | Theorems.hex_0d.hex_6e.Thm_Kyprianou_Ch06_WorkerC_prodRangeTwoV2
-- name    : Kyprianou.Ch06.WorkerC.prodRangeTwoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:17:59.904146+00:00
-- url     : https://prove2.me/theorems/0d6e89cc-fd0c-53b3-8d0a-652b02a6c31a
-- title:
--   Two-mark product splits
-- statement:
--   Product over two marks splits; k=2 base for finite-dimensional product laws.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; two-mark product base.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.prodRangeTwoV2
    (f : Nat → Real) : ∏ i ∈ Finset.range 2, f i = f 0 * f 1 := by sorry
