-- Prove2me | Theorems.hex_2b.hex_e1.Thm_Kyprianou_Ch05_cosineExponentialSmallMeanV1
-- name    : Kyprianou.Ch05.cosineExponentialSmallMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:24:39.437815+00:00
-- url     : https://prove2.me/theorems/2be15d91-8d27-4df4-be08-e41392d546c5
-- title:
--   Small Cesaro exponential cosine means for large weights
-- statement:
--   Use the proved cosine sublevel density result at absolute nonzero frequency; choose K so the exponential tail is small.
-- source:
--   Kyprianou (2006), Exercise 5.9; Wiener argument

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.cosineExponentialSmallMeanV1
    (t : ℝ) (ht : 0 < t) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ m y : ℝ, M ≤ m → y ≠ 0 →
      ∃ R : ℝ, ∀ U : ℝ, R ≤ U →
        (∫⁻ u in Icc (0 : ℝ) U,
          ENNReal.ofReal (Real.exp (-2 * t * (m * (1 - Real.cos (u * y))))) ∂volume) *
          (ENNReal.ofReal U)⁻¹ ≤ ε := by sorry
