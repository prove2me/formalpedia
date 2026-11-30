-- Prove2me | Theorems.hex_20.hex_95.Thm_Kyprianou_Ch06_WorkerC1_finiteGridResidualMaximalBound
-- name    : Kyprianou.Ch06.WorkerC1.finiteGridResidualMaximalBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T04:58:21.56758+00:00
-- url     : https://prove2.me/theorems/209535e7-d39e-5a35-8f5c-16085e5e66e7
-- title:
--   Finite-grid maximal bound from stopped residual integral estimates
-- statement:
--   For an adapted integrable sequence whose integrals on each observable event are bounded in absolute value by the integral of a terminal envelope plus a constant times its probability, the probability of a first positive threshold crossing on a finite grid is bounded by the expected absolute terminal envelope divided by the threshold minus the constant.
-- source:
--   First-crossing maximal inequality for the regenerative contact-mesh construction.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.finiteGridResidualMaximalBound
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (F : Nat → MeasurableSpace Omega)
    (hF : Monotone F) (hLe : ∀ i, F i ≤ (inferInstance : MeasurableSpace Omega))
    (Z : Nat → Omega → Real) (V : Omega → Real)
    (hZ : ∀ i, Measurable[F i] (Z i)) (hZi : ∀ i, Integrable (Z i) P)
    (hVi : Integrable V P) (a e : Real) (ha : 0 ≤ a) (he : a < e)
    (hEst : ∀ i E, MeasurableSet[F i] E →
      |∫ w in E, Z i w ∂P| ≤ (∫ w in E, |V w| ∂P) + a * P.real E)
    (N : Nat) :
    (e-a) * P.real {w | ∃ i ∈ Finset.range N, e < Z i w} ≤
      ∫ w, |V w| ∂P := by
  sorry
