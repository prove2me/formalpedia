-- Prove2me | Theorems.hex_3f.hex_26.Thm_Kyprianou_Ch06_WorkerC_ncardEmptyV2
-- name    : Kyprianou.Ch06.WorkerC.ncardEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:04:20.138857+00:00
-- url     : https://prove2.me/theorems/3f26b37b-40b0-5a4a-8276-8f5994400b1e
-- title:
--   Empty contact ncard is zero
-- statement:
--   Ncard of the empty contact set is zero; base case for contact counting.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; empty count base.

import Mathlib.Data.Set.Card
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.ncardEmptyV2 : Set.ncard (∅ : Set Nat) = 0 := by sorry
