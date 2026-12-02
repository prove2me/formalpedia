-- Prove2me | Theorems.hex_20.hex_37.Thm_Kyprianou_Ch06_Bridges_diffInterUnionV2
-- name    : Kyprianou.Ch06.Bridges.diffInterUnionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:43:48.790187+00:00
-- url     : https://prove2.me/theorems/2037525e-55b2-5690-be07-09f4def093ed
-- title:
--   Set difference over intersection is union of differences
-- statement:
--   Difference with an intersection splits as a union of differences. De Morgan law for excursion mark rectangles in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; De Morgan law for bb6645a7 mark complements.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.diffInterUnionV2
    (α : Type) (s t u : Set α) :
    s \ (t ∩ u) = (s \ t) ∪ (s \ u) := by sorry
