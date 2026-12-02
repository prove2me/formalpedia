-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.preimageDiffV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:49:17.322244+00:00
-- url     : https://prove2.me/submissions/bee2cd45-c380-48b0-93da-3147bd09678f

import Mathlib
set_option autoImplicit false
theorem solution (α β : Type) (f : α → β) (s t : Set β) :
    f ⁻¹' (s \ t) = (f ⁻¹' s) \ (f ⁻¹' t) := by
  ext x
  simp
