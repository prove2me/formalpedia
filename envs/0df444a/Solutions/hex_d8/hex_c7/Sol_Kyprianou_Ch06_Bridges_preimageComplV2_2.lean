-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.preimageComplV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:36.962893+00:00
-- url     : https://prove2.me/submissions/d9f5c643-5dd2-4b0a-8f28-cff966709a65

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) (s : Set β) :
    f ⁻¹' sᶜ = (f ⁻¹' s)ᶜ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
