-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.unionSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:38.595674+00:00
-- url     : https://prove2.me/submissions/e369459b-37be-4a57-8b8f-3c6b2981dfaf

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S ∪ S = S := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
