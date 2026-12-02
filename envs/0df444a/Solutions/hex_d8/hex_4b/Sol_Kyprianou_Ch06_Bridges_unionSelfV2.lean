-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.unionSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:48:48.031874+00:00
-- url     : https://prove2.me/submissions/25b08cb6-5075-44bf-b787-93b690912090

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S ∪ S = S := by
  simp
