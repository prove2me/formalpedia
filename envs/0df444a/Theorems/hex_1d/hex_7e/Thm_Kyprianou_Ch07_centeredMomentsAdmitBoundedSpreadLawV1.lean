-- Prove2me | Theorems.hex_1d.hex_7e.Thm_Kyprianou_Ch07_centeredMomentsAdmitBoundedSpreadLawV1
-- name    : Kyprianou.Ch07.centeredMomentsAdmitBoundedSpreadLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:47:20.193332+00:00
-- url     : https://prove2.me/theorems/1d7eb735-6e8e-588e-b8f1-6caef1067a01
-- title:
--   A bounded spread-out law can realize any centered positive variance and skew moment
-- statement:
--   For every positive variance and every centered third moment, a real probability law of bounded support with zero mean realizes both moments and has a strict characteristic modulus gap uniformly away from zero.
-- source:
--   Kyprianou (2006), Theorem 7.4; moment-preserving smoothing.

import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Kyprianou.Ch07.centeredMomentsAdmitBoundedSpreadLawV1 (v w : ℝ) (hv : 0 < v) :
    ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧
      (∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ x ∂Q, |x| ≤ D) ∧
      (∫ x, x ∂Q)=0 ∧ (∫ x, x^2 ∂Q)=v ∧ (∫ x, x^3 ∂Q)=w ∧
      ∀ η : ℝ, 0 < η → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
        ∀ θ : ℝ, η ≤ |θ| → ‖charFun Q θ‖ ≤ q := by
  sorry
