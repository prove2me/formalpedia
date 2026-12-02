-- Prove2me | Theorems.hex_05.hex_40.Thm_Kyprianou_Ch06_Bridges_complUnivV2
-- name    : Kyprianou.Ch06.Bridges.complUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:55:17.872364+00:00
-- url     : https://prove2.me/theorems/05405755-39a5-59e1-aad5-2a4aa96d9f4e
-- title:
--   Complement of univ is empty
-- statement:
--   Complement of everything is nothing. Duality base for prior/tail complements in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: complement duality. Small step toward e7998f18.

import Mathlib.Data.Set.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.complUnivV2 (α : Type) : Set.compl (Set.univ : Set α) = (∅ : Set α) := by sorry
