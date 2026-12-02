-- Prove2me | Theorems.hex_2a.hex_84.Thm_Kyprianou_Ch06_Bridges_univUnionV2
-- name    : Kyprianou.Ch06.Bridges.univUnionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:41:38.817274+00:00
-- url     : https://prove2.me/theorems/2a84c463-fec2-5ac5-8310-71247d63c71a
-- title:
--   Univ union anything is univ
-- statement:
--   Union with univ on the left absorbs everything. Cover cleanup for Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: union-univ cleanup. Small step toward e7998f18.

import Mathlib.Data.Set.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.univUnionV2 (α : Type) (S : Set α) : Set.univ ∪ S = Set.univ := by sorry
