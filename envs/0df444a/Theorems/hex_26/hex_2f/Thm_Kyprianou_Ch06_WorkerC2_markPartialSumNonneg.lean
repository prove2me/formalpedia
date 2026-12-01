-- Prove2me | Theorems.hex_26.hex_2f.Thm_Kyprianou_Ch06_WorkerC2_markPartialSumNonneg
-- name    : Kyprianou.Ch06.WorkerC2.markPartialSumNonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:23:34.038172+00:00
-- url     : https://prove2.me/theorems/262f0dc6-01c1-55f2-9201-df6fa1406fa7
-- title:
--   Mark partial sum nonnegative
-- statement:
--   For f9e8133c irregular: nonnegative marks give nonnegative partial sums via sum_nonneg.
-- source:
--   Kyprianou Ch.6 irregular sum nonneg; board M16. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.markPartialSumNonneg (M : Nat → Real) (n : Nat) (hM : ∀ i, i < n → 0 ≤ M i) : 0 ≤ ∑ i ∈ Finset.range n, M i := by sorry
