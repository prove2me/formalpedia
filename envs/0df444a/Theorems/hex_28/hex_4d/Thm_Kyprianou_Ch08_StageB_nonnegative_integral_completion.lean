-- Prove2me | Theorems.hex_28.hex_4d.Thm_Kyprianou_Ch08_StageB_nonnegative_integral_completion
-- name    : Kyprianou.Ch08.StageB.nonnegative_integral_completion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:47:42.291132+00:00
-- url     : https://prove2.me/theorems/284da9d2-dcdc-5027-98f3-73bfacd0571b
-- title:
--   Completion preserves a nonnegative payoff integral
-- statement:
--   The integral of a nonnegative almost-everywhere measurable payoff is unchanged on completing the probability space, without any finiteness assumption.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

theorem Kyprianou.Ch08.StageB.nonnegative_integral_completion {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ≥0∞) (hf : AEMeasurable f P) :
    (∫⁻ w, f w ∂P.completion) = ∫⁻ w, f w ∂P := by sorry
