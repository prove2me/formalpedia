-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ofRealEqZeroIffV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:16:30.825206+00:00
-- url     : https://prove2.me/submissions/00668dec-da1e-49ca-8c39-b351e89310d7

import Mathlib
theorem solution (q : Real) (hq : 0 ≤ q) : (ENNReal.ofReal q = 0 ↔ q = 0) := by
  rw [ENNReal.ofReal_eq_zero]
  constructor
  · intro hle
    exact le_antisymm hle hq
  · intro heq
    rw [heq]
