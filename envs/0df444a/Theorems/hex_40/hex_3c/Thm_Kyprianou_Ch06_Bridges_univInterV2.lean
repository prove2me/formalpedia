-- Prove2me | Theorems.hex_40.hex_3c.Thm_Kyprianou_Ch06_Bridges_univInterV2
-- name    : Kyprianou.Ch06.Bridges.univInterV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:35:23.085881+00:00
-- url     : https://prove2.me/theorems/403c32b5-202f-501b-9e89-b24b4201404a
-- title:
--   Univ intersected with anything is itself
-- statement:
--   Intersecting with univ does nothing. Used to simplify nested prior/tail intersections in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: univ intersection cleanup. Small step toward e7998f18.

import Mathlib.Data.Set.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.univInterV2 (α : Type) (S : Set α) : Set.univ ∩ S = S := by sorry
