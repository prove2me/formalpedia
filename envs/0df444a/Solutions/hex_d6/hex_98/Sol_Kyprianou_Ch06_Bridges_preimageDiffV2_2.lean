-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.preimageDiffV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:26.526085+00:00
-- url     : https://prove2.me/submissions/2017258d-befe-44c1-95a0-a3397f590e2c

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) (s t : Set β) :
    f ⁻¹' (s \ t) = (f ⁻¹' s) \ (f ⁻¹' t) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
