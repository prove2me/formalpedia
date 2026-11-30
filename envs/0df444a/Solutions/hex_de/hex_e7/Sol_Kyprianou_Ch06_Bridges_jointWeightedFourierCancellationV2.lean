-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.jointWeightedFourierCancellationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:21:21.417559+00:00
-- url     : https://prove2.me/submissions/ffa48bda-7665-4ccd-9559-4b7dc9fb57bc

import Theorems.hex_7c.hex_f2.Thm_Kyprianou_Ch06_Bridges_bivariateCharacteristicIntegralDeterminesMeasureV1
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false
theorem solution (mu nu : Measure (NNReal × Real))
    (w : NNReal × Real → ENNReal) (hw : Measurable w)
    (hm0 : ∀ᵐ z ∂mu, w z ≠ 0) (hmT : ∀ᵐ z ∂mu, w z ≠ ⊤)
    (hn0 : ∀ᵐ z ∂nu, w z ≠ 0) (hnT : ∀ᵐ z ∂nu, w z ≠ ⊤)
    [IsFiniteMeasure (mu.withDensity w)] [IsFiniteMeasure (nu.withDensity w)]
    (h : ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex))
        ∂mu.withDensity w) =
      (∫ z, Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex))
        ∂nu.withDensity w)) : mu = nu := by
  have heq := Kyprianou.Ch06.Bridges.bivariateCharacteristicIntegralDeterminesMeasureV1
    (mu.withDensity w) (nu.withDensity w) h
  calc
    mu = (mu.withDensity w).withDensity (fun z => (w z)⁻¹) :=
      (withDensity_inv_same hw hm0 hmT).symm
    _ = (nu.withDensity w).withDensity (fun z => (w z)⁻¹) :=
      congrArg (fun m : Measure (NNReal × Real) =>
        m.withDensity (fun z => (w z)⁻¹)) heq
    _ = nu := withDensity_inv_same hw hn0 hnT
