-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.preimageInterV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:03.201899+00:00
-- url     : https://prove2.me/submissions/7c1381af-5eb0-4f6b-ae77-69bd7df42d61

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) (s t : Set β) :
    f ⁻¹' (s ∩ t) = f ⁻¹' s ∩ f ⁻¹' t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
