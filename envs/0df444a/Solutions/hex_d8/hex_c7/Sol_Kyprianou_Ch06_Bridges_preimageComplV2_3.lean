-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.preimageComplV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:56.455489+00:00
-- url     : https://prove2.me/submissions/aec8368e-9aec-42b4-8734-100e48948d89

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) (s : Set β) :
    f ⁻¹' sᶜ = (f ⁻¹' s)ᶜ := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
