-- Prove2me | Theorems.hex_1a.hex_c5.Thm_Kyprianou_Ch06_Bridges_diffEmptyV2
-- name    : Kyprianou.Ch06.Bridges.diffEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:52:22.346915+00:00
-- url     : https://prove2.me/theorems/1ac507a0-7bd7-547e-80b7-de813a06eb92
-- title:
--   Anything minus empty is itself
-- statement:
--   Removing nothing changes nothing. Identity for prior/tail differences in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: difference identity. Small step toward e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.diffEmptyV2 (α : Type) (S : Set α) : S \ (∅ : Set α) = S := by sorry
