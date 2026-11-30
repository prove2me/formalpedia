-- Prove2me | Theorems.hex_00.hex_54.Thm_Kyprianou_Ch05_WorkerF_normalizedPushforwardApply
-- name    : Kyprianou.Ch05.WorkerF.normalizedPushforwardApply
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:53:36.0923+00:00
-- url     : https://prove2.me/theorems/00547fc8-3893-473f-83af-f0f04c5dff91
-- title:
--   normalizedPushforwardApply
-- statement:
--   Evaluation of a normalised restricted pushforward on any measurable target set.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.normalizedPushforwardApply
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (E : Set Ω) (f : Ω → ℝ) (S : Set ℝ)
    (hE : NullMeasurableSet E P) (hf : AEMeasurable f (P.restrict E))
    (hS : MeasurableSet S) :
    (((P E)⁻¹ • Measure.map f (P.restrict E)) S).toReal =
      (P {w | w ∈ E ∧ f w ∈ S}).toReal / (P E).toReal  := by
  sorry
