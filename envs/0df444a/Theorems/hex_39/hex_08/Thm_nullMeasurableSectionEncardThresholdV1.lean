-- Prove2me | Theorems.hex_39.hex_08.Thm_nullMeasurableSectionEncardThresholdV1
-- name    : nullMeasurableSectionEncardThresholdV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:04:30.707526+00:00
-- url     : https://prove2.me/theorems/3908954c-637c-55b2-83e9-b4a870cf883d
-- title:
--   Null measurability of cardinality thresholds for a measurable random graph
-- statement:
--   For a measurable random graph over a standard Borel index, the event that its section contains at least n distinct points is measurable after completion, under any s-finite sample measure.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_6b.hex_ef.Thm_MeasurableSet_nullMeasurableSet_snd
import Mathlib.Data.Set.Card
open MeasureTheory Set Function
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem nullMeasurableSectionEncardThresholdV1
    {T Ω : Type} [MeasurableSpace T] [StandardBorelSpace T] [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (D : Set (T × Ω)) (hD : MeasurableSet D) (n : ℕ) :
    NullMeasurableSet {w : Ω | (n : ENat) ≤ {t : T | (t,w) ∈ D}.encard} P := by sorry
