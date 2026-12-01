-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftPreimageBoundedV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:01:59.846964+00:00
-- url     : https://prove2.me/submissions/9255951d-0bb2-45bb-ad8a-e2a1559b2cb3

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s t a : NNReal) (h : s ≤ a) : (a - s ≤ t ↔ a ≤ s + t) := by
  have _h : s ≤ a := h
  rw [tsub_le_iff_right, add_comm s t]
