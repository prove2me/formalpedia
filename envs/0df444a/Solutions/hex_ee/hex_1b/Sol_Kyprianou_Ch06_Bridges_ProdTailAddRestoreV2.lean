-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdTailAddRestoreV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:00:07.827461+00:00
-- url     : https://prove2.me/submissions/feb609f8-eb6e-4209-8d49-c874d396e4f5

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) (a : NNReal × E) (h : s ≤ a.1) :
    s + (a.1 - s) = a.1 := by
  rw [add_comm]
  exact tsub_add_cancel_of_le h
