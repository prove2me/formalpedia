-- Prove2me | Theorems.hex_2e.hex_97.Thm_Kyprianou_Ch05_cosineExponentialMixedSmallMeanV1
-- name    : Kyprianou.Ch05.cosineExponentialMixedSmallMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:26:41.05966+00:00
-- url     : https://prove2.me/theorems/2e9769b5-0e1e-4f67-9a6b-8f05a814f616
-- title:
--   Small mixed cosine-exponential Cesaro mean
-- statement:
--   Apply the pointwise small cosine-exponential mean at nonzero frequencies, reverse Fatou for the integrated means, and Tonelli to exchange the frequency and time integrals.
-- source:
--   Kyprianou (2006), Exercise 5.9; Jensen-Wiener argument

import Mathlib
open MeasureTheory Filter Set Function
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.cosineExponentialMixedSmallMeanV1
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hzero : μ {0} = 0)
    (t : ℝ) (ht : 0 < t) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ m : ℝ, M ≤ m →
      ∃ R : ℝ, ∀ U : ℝ, R ≤ U →
        (∫⁻ u in Icc (0 : ℝ) U,
          ∫⁻ z, ENNReal.ofReal (Real.exp (-2 * t * (m * (1 - Real.cos (u * z)))))
            ∂μ ∂volume) * (ENNReal.ofReal U)⁻¹ ≤ ε := by sorry
