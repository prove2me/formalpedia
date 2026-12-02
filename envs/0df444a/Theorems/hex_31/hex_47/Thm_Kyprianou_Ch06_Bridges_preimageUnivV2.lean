-- Prove2me | Theorems.hex_31.hex_47.Thm_Kyprianou_Ch06_Bridges_preimageUnivV2
-- name    : Kyprianou.Ch06.Bridges.preimageUnivV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T11:52:45.485828+00:00
-- url     : https://prove2.me/theorems/3147f670-aff9-56ea-809d-a3f2529ff668
-- title:
--   Preimage of univ is univ
-- statement:
--   Every point maps into univ, so its preimage is everything. Handles full mark constraints pulled back through the tail-shift map in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; full preimage for e7998f18.

import Mathlib.Data.Set.Operations
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.preimageUnivV2
    (α β : Type) (f : α -> β) :
    Set.preimage f (Set.univ : Set β) = Set.univ := by sorry
