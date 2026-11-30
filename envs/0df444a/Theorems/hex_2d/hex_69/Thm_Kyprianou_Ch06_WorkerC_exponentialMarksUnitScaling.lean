-- Prove2me | Theorems.hex_2d.hex_69.Thm_Kyprianou_Ch06_WorkerC_exponentialMarksUnitScaling
-- name    : Kyprianou.Ch06.WorkerC.exponentialMarksUnitScaling
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:40:28.906481+00:00
-- url     : https://prove2.me/theorems/2d69aec9-764a-5280-87a5-9aa09fba1ecb
-- title:
--   Independent exponential marks scale to independent unit-rate real marks
-- statement:
--   Multiplying independent nonnegative exponential marks of common positive rate a by a and coercing to real gives independent real marks each with unit exponential law.
-- source:
--   Kyprianou (2006), Definition 6.1; reduction to the unit exponential residual-suffix theorem.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.HasLaw
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Scale independent exponential marks to unit-rate real waiting times. -/

theorem Kyprianou.Ch06.WorkerC.exponentialMarksUnitScaling {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (M : Nat → Omega → NNReal) (hM : ∀ i, Measurable (M i))
    (hInd : iIndepFun M P) (a : NNReal) (ha : 0 < a)
    (hExp : ∀ (i : Nat) (t : NNReal), P {w | t < M i w} =
      ENNReal.ofReal (Real.exp (-(a : Real) * (t : Real)))) :
    let T : Nat → Omega → Real := fun i w => ((a * M i w : NNReal) : Real)
    (∀ i, Measurable (T i)) ∧ iIndepFun T P ∧
      ∀ i, HasLaw (T i) (expMeasure 1) P := by
  sorry
