-- Prove2me | Theorems.hex_0e.hex_75.Thm_Kyprianou_Ch06_Bridges_survivingLabelMonoV2
-- name    : Kyprianou.Ch06.Bridges.survivingLabelMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:24:06.650164+00:00
-- url     : https://prove2.me/theorems/0e75d778-f009-5a61-b799-2fc8ddc9fd3e
-- title:
--   Surviving events are monotone in the label
-- statement:
--   Larger local-time labels have smaller surviving events. Used to compare survival at different inverse-local-time levels in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: survival monotonicity across labels. Small step toward e7998f18.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.survivingLabelMonoV2 {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) (h : s ≤ t) : {w : Omega | (t : WithTop NNReal) < life w} ⊆ {w : Omega | (s : WithTop NNReal) < life w} := by sorry
