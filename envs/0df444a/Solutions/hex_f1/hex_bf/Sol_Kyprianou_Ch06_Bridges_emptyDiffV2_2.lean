-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.emptyDiffV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:48.241748+00:00
-- url     : https://prove2.me/submissions/34aa025e-dd41-43c2-b2ac-aa864fdec025

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : (∅ : Set α) \ S = (∅ : Set α) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
