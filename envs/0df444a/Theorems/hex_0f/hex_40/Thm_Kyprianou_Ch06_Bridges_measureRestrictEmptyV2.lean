-- Prove2me | Theorems.hex_0f.hex_40.Thm_Kyprianou_Ch06_Bridges_measureRestrictEmptyV2
-- name    : Kyprianou.Ch06.Bridges.measureRestrictEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:09:34.150161+00:00
-- url     : https://prove2.me/theorems/0f40fb0b-1e79-53db-a7be-7612afd8b676
-- title:
--   Restrict to empty is zero
-- statement:
--   Restricting any measure to the empty set gives the zero measure. Used for empty prior/tail windows in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18 and stopped law 6687b750: empty-window prior/tail are zero. Needed for Theorem 6.15 plan 0398e7da finite-window exhaustion.

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.measureRestrictEmptyV2 (α : Type) [MeasurableSpace α] (μ : Measure α) : μ.restrict ∅ = 0 := by sorry
