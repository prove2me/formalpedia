-- Prove2me | Theorems.hex_2a.hex_5f.Thm_Kyprianou_Ch06_WorkerA_bertMovingTailThresholdIntegral
-- name    : Kyprianou.Ch06.WorkerA.bertMovingTailThresholdIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:15:38.63857+00:00
-- url     : https://prove2.me/theorems/2a5f4954-67fc-51ec-aa31-fe9ac8847a24
-- title:
--   Moving tail thresholds integrate to the capped reciprocal rate
-- statement:
--   Integrating over positive times up to T the mark mass with threshold r(x) at least t equals the integral of the positive part of min(T,r(x)).
-- source:
--   Maller (2018), necessity estimate specialised to driftless bounded variation.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertMovingTailThresholdIntegral (mu : Measure Real) [SFinite mu] (s : Set Real)
    (r : Real → Real) (hr : Measurable r) (T : Real) :
    (∫⁻ t in Ioc (0 : Real) T, mu (s ∩ {x | t ≤ r x}) ∂volume) =
      ∫⁻ x in s, ENNReal.ofReal (min T (r x)) ∂mu := by
  sorry
