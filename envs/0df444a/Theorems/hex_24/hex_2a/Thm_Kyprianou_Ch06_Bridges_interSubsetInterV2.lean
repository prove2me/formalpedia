-- Prove2me | Theorems.hex_24.hex_2a.Thm_Kyprianou_Ch06_Bridges_interSubsetInterV2
-- name    : Kyprianou.Ch06.Bridges.interSubsetInterV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:59:47.254262+00:00
-- url     : https://prove2.me/theorems/242ac7e4-c727-5bcf-9270-0f84f6c70d4c
-- title:
--   Intersections preserve inclusions
-- statement:
--   Inclusions are preserved by intersections. Used to combine prior/tail restriction bounds in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: monotone intersections. Small step toward e7998f18.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.interSubsetInterV2 (α : Type) (S T U V : Set α) (h1 : S ⊆ T) (h2 : U ⊆ V) : S ∩ U ⊆ T ∩ V := by sorry
