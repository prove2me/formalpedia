-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.emptyDiffV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:42.373928+00:00
-- url     : https://prove2.me/submissions/cb40c015-ea1c-40cb-9cbb-740b29e5be25

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : (∅ : Set α) \ S = (∅ : Set α) := by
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
