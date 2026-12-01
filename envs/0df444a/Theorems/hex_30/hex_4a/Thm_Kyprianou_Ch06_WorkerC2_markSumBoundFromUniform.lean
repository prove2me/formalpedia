-- Prove2me | Theorems.hex_30.hex_4a.Thm_Kyprianou_Ch06_WorkerC2_markSumBoundFromUniform
-- name    : Kyprianou.Ch06.WorkerC2.markSumBoundFromUniform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:16:22.043331+00:00
-- url     : https://prove2.me/theorems/304a1a08-5f48-51a7-a97d-80aa6bb4e3b6
-- title:
--   Mark sum bounded uniformly
-- statement:
--   For f9e8133c irregular: uniform mark bound lifts to partial sum via Finset.sum_le_sum. Supports L_t control.
-- source:
--   Kyprianou Ch.6 irregular mark control; board M16. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.markSumBoundFromUniform (M : Nat → Real) (K : Real) (n : Nat) (hM : ∀ i, i < n → M i ≤ K) : ∑ i ∈ Finset.range n, M i ≤ n * K := by sorry
