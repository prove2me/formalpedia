-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.measureRestrictBotV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:08.722889+00:00
-- url     : https://prove2.me/submissions/ee9fc96a-391d-4b6c-b09e-430c6eb4d6ca

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
set_option autoImplicit false
open MeasureTheory
theorem solution
    (α : Type) [MeasurableSpace α] (μ : Measure α) :
    μ.restrict (∅ : Set α) = 0 := by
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
