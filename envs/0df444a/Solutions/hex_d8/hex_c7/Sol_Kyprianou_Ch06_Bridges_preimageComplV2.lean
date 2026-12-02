-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.preimageComplV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:51:25.904423+00:00
-- url     : https://prove2.me/submissions/e7dc86d9-b4c5-4963-ae07-68a7e29e1046

import Mathlib
set_option autoImplicit false
theorem solution (α β : Type) (f : α → β) (s : Set β) :
    f ⁻¹' sᶜ = (f ⁻¹' s)ᶜ := by
  ext x
  simp
