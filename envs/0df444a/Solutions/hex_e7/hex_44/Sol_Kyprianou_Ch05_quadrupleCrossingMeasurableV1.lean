-- Prove2me | solution 1 for Kyprianou.Ch05.quadrupleCrossingMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:01:31.723136+00:00
-- url     : https://prove2.me/submissions/15ee8f23-b12c-4136-83b0-8863caefdd1e

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Measurability of the bivariate strict passage crossing region. -/
theorem solution
    (x : Real) (T S B A : Set Real)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    MeasurableSet {q : (Real × Real) × (Real × Real) |
      q.2.1 ∈ T ∧ q.1.1 ∈ S ∧ x - q.1.2 ∈ B ∧
      q.1.2 + q.2.2 - x ∈ A ∧
      q.1.2 ≤ x ∧ x < q.1.2 + q.2.2} := by
  have h1 : Measurable (fun q : (Real × Real) × (Real × Real) => q.2.1) := by fun_prop
  have h2 : Measurable (fun q : (Real × Real) × (Real × Real) => q.1.1) := by fun_prop
  have h3 : Measurable (fun q : (Real × Real) × (Real × Real) => x - q.1.2) := by fun_prop
  have h4 : Measurable (fun q : (Real × Real) × (Real × Real) => q.1.2 + q.2.2 - x) := by fun_prop
  have h5 : Measurable (fun q : (Real × Real) × (Real × Real) => q.1.2) := by fun_prop
  have h6 : Measurable (fun q : (Real × Real) × (Real × Real) => q.1.2 + q.2.2) := by fun_prop
  exact (h1 hT).inter ((h2 hS).inter ((h3 hB).inter ((h4 hA).inter
    ((measurableSet_le h5 measurable_const).inter (measurableSet_lt measurable_const h6)))))
