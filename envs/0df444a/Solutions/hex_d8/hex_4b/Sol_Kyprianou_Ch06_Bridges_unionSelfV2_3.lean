-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.unionSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:05.116688+00:00
-- url     : https://prove2.me/submissions/aa9ce318-9a99-4c47-9333-796a42dbc261

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S ∪ S = S := by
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
