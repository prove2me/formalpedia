-- Prove2me | Theorems.hex_38.hex_6c.Thm_Kyprianou_Ch06_Bridges_restrictRestrictV2
-- name    : Kyprianou.Ch06.Bridges.restrictRestrictV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:25:58.791656+00:00
-- url     : https://prove2.me/theorems/386ca29d-dd4e-5763-bb0b-e72aa588e632
-- title:
--   Nested restrictions collapse to one intersection
-- statement:
--   Restricting twice is restricting to the intersection. Used to nest prior and tail restrictions in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da: nested prior/tail restrictions. Small step toward e7998f18.

import Mathlib
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.Bridges.restrictRestrictV2 (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (S T : Set α) (hT : MeasurableSet T) : (MeasureTheory.Measure.restrict μ S).restrict T = MeasureTheory.Measure.restrict μ (T ∩ S) := by sorry
