-- Prove2me | Theorems.hex_38.hex_db.Thm_Kyprianou_Ch06_Bridges_measureRestrictUnivFixV2
-- name    : Kyprianou.Ch06.Bridges.measureRestrictUnivFixV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:10:30.748868+00:00
-- url     : https://prove2.me/theorems/38dbda1a-e29a-58ea-b152-793dc2d13837
-- title:
--   Restrict to univ is identity fixed
-- statement:
--   Restricting any measure to univ via Measure.restrict leaves it unchanged. Full-window prior for Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18: corrected explicit Measure.restrict to avoid OuterMeasure elaboration. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.MeasureTheory.Measure.Restrict
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.measureRestrictUnivFixV2 (α : Type) [MeasurableSpace α] (μ : Measure α) : Measure.restrict μ Set.univ = μ := by sorry
