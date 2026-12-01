-- Prove2me | Theorems.hex_19.hex_b0.Thm_Kyprianou_Ch06_Bridges_restrictEmptyV2
-- name    : Kyprianou.Ch06.Bridges.restrictEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:19:57.672162+00:00
-- url     : https://prove2.me/theorems/19b03367-6e47-57c3-9102-f5d9c4e1fd2a
-- title:
--   Restriction to the empty set vanishes
-- statement:
--   Restricting any measure to the empty set gives zero. Used to handle empty prior/tail pieces in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: empty restriction base for prior/tail partition. Small step toward e7998f18.

import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.restrictEmptyV2 (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) : MeasureTheory.Measure.restrict μ ∅ = 0 := by sorry
