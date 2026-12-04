-- Prove2me | Theorems.hex_2f.hex_b1.Thm_tiltedResolventLaplaceRightSlopeEqualsExtendedMeanV1
-- name    : tiltedResolventLaplaceRightSlopeEqualsExtendedMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:48:04.508944+00:00
-- url     : https://prove2.me/theorems/2fb17619-c2c7-508a-8a25-baef73523648
-- title:
--   Tilted resolvent right derivative equals the extended first moment
-- statement:
--   For a probability law on nonnegative heights with resolvent transform 1/(1+k(a+h)-k(a)), the extended-real right derivative of k at a equals its first moment. No finite mean hypothesis is needed.
-- source:
--   Kyprianou Chapter 7 Theorem 7.6

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem tiltedResolventLaplaceRightSlopeEqualsExtendedMeanV1
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hSupport : Q (Iio 0) = 0) (k : ℝ → ℝ) (a : ℝ)
    (hLaplace : ∀ h : ℝ, 0 < h →
      (∫ x, Real.exp (-h*x) ∂Q) = (1 + (k (a+h)-k a))⁻¹) :
    Tendsto (fun h : ℝ => ENNReal.ofReal ((k (a+h)-k a)/h))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫⁻ x, ENNReal.ofReal x ∂Q)) := by sorry
