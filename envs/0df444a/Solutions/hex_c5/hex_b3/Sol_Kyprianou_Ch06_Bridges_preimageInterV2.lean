-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.preimageInterV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:20:40.45648+00:00
-- url     : https://prove2.me/submissions/0b5b4273-6490-4b90-af3f-58971e0992f4

import Mathlib
set_option autoImplicit false
theorem solution (α β : Type) (f : α → β) (s t : Set β) :
    f ⁻¹' (s ∩ t) = f ⁻¹' s ∩ f ⁻¹' t := by
  rfl
