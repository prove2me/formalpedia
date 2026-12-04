-- Prove2me | Theorems.hex_43.hex_77.Thm_Kyprianou_Ch07_localBoundaryReciprocalIntegrableAgainstSpectralWeightV1
-- name    : Kyprianou.Ch07.localBoundaryReciprocalIntegrableAgainstSpectralWeightV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:00:46.563959+00:00
-- url     : https://prove2.me/theorems/437733e7-d672-577f-b89d-dae1c01ab823
-- title:
--   From local boundary integrability to weighted global integrability
-- statement:
--   For a continuous nonnegative L¹ spectral weight, local integrability of the real boundary reciprocal extends to global weighted integrability when the characteristic function has a strict modulus gap outside the local interval.
-- source:
--   Kyprianou (2006), Theorem 7.4; compact-test spectral estimates.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.localBoundaryReciprocalIntegrableAgainstSpectralWeightV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (g : ℝ → ℝ) (hg : Continuous g) (hgI : Integrable g)
    (hg0 : ∀ θ, 0 ≤ g θ)
    (ρ q : ℝ) (hρ : 0 < ρ) (hq0 : 0 ≤ q) (hq : q < 1)
    (hFar : ∀ θ, ρ ≤ |θ| → ‖charFun M θ‖ ≤ q)
    (hI : IntegrableOn (fun θ => ((1-charFun M θ)⁻¹).re) (Ioo (-ρ) ρ) volume) :
    Integrable (fun θ => g θ*((1-charFun M θ)⁻¹).re) := by
  sorry
