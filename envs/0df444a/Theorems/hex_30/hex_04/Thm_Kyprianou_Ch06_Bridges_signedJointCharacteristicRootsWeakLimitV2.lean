-- Prove2me | Theorems.hex_30.hex_04.Thm_Kyprianou_Ch06_Bridges_signedJointCharacteristicRootsWeakLimitV2
-- name    : Kyprianou.Ch06.Bridges.signedJointCharacteristicRootsWeakLimitV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:57:49.875638+00:00
-- url     : https://prove2.me/theorems/3004d7dc-7c71-5f20-bcb3-6696aaf128cf
-- title:
--   Signed joint characteristic convolution roots persist under weak limits
-- statement:
--   For probability laws on nonnegative time and real position supported on a fixed spatial half-line, a weak limit retains each fixed-order joint characteristic convolution root.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.signedJointCharacteristicRootsWeakLimitV2 (positive : Bool) (m : Nat) (hm : 0 < m)
    (mu : Nat → ProbabilityMeasure (NNReal × Real)) (nu : ProbabilityMeasure (NNReal × Real))
    (hlim : Tendsto mu atTop (𝓝 nu))
    (hs : ∀ n, ∀ᵐ z ∂(mu n : Measure (NNReal × Real)), if positive then 0 ≤ z.2 else z.2 ≤ 0)
    (hr : ∀ n, ∃ p : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂(mu n : Measure (NNReal × Real))) =
      (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂(p : Measure (NNReal × Real)))^m) :
    ∃ p : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂(nu : Measure (NNReal × Real))) =
      (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂(p : Measure (NNReal × Real)))^m := by
  sorry
