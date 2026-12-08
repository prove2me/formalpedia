-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.measureMapIdV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:07.944179+00:00
-- url     : https://prove2.me/submissions/9cb2ce10-edbd-48f0-a7fe-dfbb313e7546

import Mathlib.MeasureTheory.Measure.Map
set_option autoImplicit false
open MeasureTheory
theorem solution
    (α : Type) [MeasurableSpace α] (μ : Measure α) :
    Measure.map id μ = μ := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
