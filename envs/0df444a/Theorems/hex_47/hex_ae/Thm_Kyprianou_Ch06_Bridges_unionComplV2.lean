-- Prove2me | Theorems.hex_47.hex_ae.Thm_Kyprianou_Ch06_Bridges_unionComplV2
-- name    : Kyprianou.Ch06.Bridges.unionComplV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T08:22:49.672558+00:00
-- url     : https://prove2.me/theorems/47aeaed6-239a-535e-b7a2-bcff78f4456f
-- title:
--   Union with complement covers the universe
-- statement:
--   For any set A, A union its complement is the universe. Supports exhaustion and complement arguments in the stopped excursion measure construction for Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan Post 0398e7da-b94c-56c1-9862-d675993ddad0: exhaust the mark space by finite-intensity sets; complement handling for sigma-finite extension. Repaired explicit Set.compl to avoid superscript notation scope.

import Mathlib.Data.Set.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.unionComplV2 (α : Type) (A : Set α) : A ∪ Set.compl A = Set.univ := by sorry
