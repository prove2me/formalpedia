-- Prove2me | Theorems.hex_19.hex_63.Thm_Kyprianou_Ch05_cosineExponentialMixedSmallMeanUniformV2
-- name    : Kyprianou.Ch05.cosineExponentialMixedSmallMeanUniformV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:26:46.066573+00:00
-- url     : https://prove2.me/theorems/1963a7d5-146f-5c94-bb7c-e165ec7f5646
-- title:
--   Uniform mass threshold for small mixed cosine-exponential Cesaro means
-- statement:
--   The mass threshold is independent of the mixing probability measure. Choose it from the single-frequency bound before selecting the mixing measure; reverse Fatou and Tonelli then apply.
-- source:
--   Kyprianou (2006), Exercise 5.9; Jensen-Wiener argument

import Mathlib
open MeasureTheory Filter Set Function
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.cosineExponentialMixedSmallMeanUniformV2
    (t : ℝ) (ht : 0 < t) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      μ {0} = 0 → ∀ m : ℝ, M ≤ m →
      ∃ R : ℝ, ∀ U : ℝ, R ≤ U →
        (∫⁻ u in Icc (0 : ℝ) U,
          ∫⁻ z, ENNReal.ofReal (Real.exp (-2 * t * (m * (1 - Real.cos (u * z)))))
            ∂μ ∂volume) * (ENNReal.ofReal U)⁻¹ ≤ ε := by sorry
