-- Prove2me | Theorems.hex_06.hex_79.Thm_Kyprianou_Ch06_Bridges_measureRestrictLeSelfV2
-- name    : Kyprianou.Ch06.Bridges.measureRestrictLeSelfV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:22:01.863432+00:00
-- url     : https://prove2.me/theorems/06799ab0-e0b4-5f67-9ff5-e155b5704544
-- title:
--   A restricted measure is bounded by the original measure
-- statement:
--   Restricting a measure to any set gives a smaller measure. Used to bound prior and tail excursion configurations by the full configuration.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: prior/tail restrictions are bounded by the full configuration. Small step toward e7998f18. Repair: qualify Measure.restrict.

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.measureRestrictLeSelfV2 (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (S : Set α) : MeasureTheory.Measure.restrict μ S ≤ μ := by sorry
