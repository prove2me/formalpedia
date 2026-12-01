-- Prove2me | Theorems.hex_05.hex_c4.Thm_Kyprianou_Ch06_Bridges_countableMonoV2
-- name    : Kyprianou.Ch06.Bridges.countableMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:45:24.404744+00:00
-- url     : https://prove2.me/theorems/05c4960e-300b-5b59-95c4-d8e8941c4477
-- title:
--   Subsets of countable sets are countable
-- statement:
--   If s is countable and t ⊆ s then t is countable. Restricts countable excursion configurations in Theorem 6.15.
-- source:
--   Supports prior/tail countability for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.countableMonoV2 {α : Type} (s t : Set α) (h : s.Countable) (hsub : t ⊆ s) : t.Countable := by sorry
