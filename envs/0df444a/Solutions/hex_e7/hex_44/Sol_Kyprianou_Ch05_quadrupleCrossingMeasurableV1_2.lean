-- Prove2me | solution 2 for Kyprianou.Ch05.quadrupleCrossingMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:12:58.449074+00:00
-- url     : https://prove2.me/submissions/b15fabf4-56f6-42bb-9151-cd33128fb9a8

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (x : Real) (T S B A : Set Real)
    (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    MeasurableSet {q : (Real × Real) × (Real × Real) |
      q.2.1 ∈ T ∧ q.1.1 ∈ S ∧ x - q.1.2 ∈ B ∧
      q.1.2 + q.2.2 - x ∈ A ∧
      q.1.2 ≤ x ∧ x < q.1.2 + q.2.2} := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
