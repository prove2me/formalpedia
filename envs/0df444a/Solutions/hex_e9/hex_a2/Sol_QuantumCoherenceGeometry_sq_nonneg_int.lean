-- Prove2me | solution 1 for QuantumCoherenceGeometry.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:22:53.117239+00:00
-- url     : https://prove2.me/submissions/c6efa0db-2156-4575-83a7-9fb4ba1ed335

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

theorem solution (x : Int) : 0 ≤ x * x := by
  nlinarith [sq_nonneg x]
