-- Prove2me | Theorems.hex_0b.hex_7d.Thm_Kyprianou_Ch06_Bridges_diffUnivV2
-- name    : Kyprianou.Ch06.Bridges.diffUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:50:13.021526+00:00
-- url     : https://prove2.me/theorems/0b7dcd40-7c58-5fec-bc0b-5ef84d65a39f
-- title:
--   Difference with univ is empty
-- statement:
--   Removing everything leaves nothing. Edge case for prior/tail differences in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: univ-difference base. Small step toward e7998f18.

import Mathlib.Data.Set.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.diffUnivV2 (α : Type) (S : Set α) : S \ Set.univ = (∅ : Set α) := by sorry
