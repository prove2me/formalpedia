-- Prove2me | solution 1 for Auto.aux_mainTwisted_four_family_aggregation_ofReal_weights
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:45:31.444588+00:00
-- url     : https://prove2.me/submissions/f9c059af-a913-4804-ade3-72313ffc0e2c

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{R E0 E1 E2 E3 : ℝ≥0∞} {C0 C1 C2 C3 : ℝ}
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (h0 : E0 ≤ ENNReal.ofReal C0 * R)
    (h1 : E1 ≤ ENNReal.ofReal (64 * C1) * R)
    (h2 : E2 ≤ ENNReal.ofReal C2 * R)
    (h3 : E3 ≤ ENNReal.ofReal (64 * C3) * R) :
    (4 : ℝ≥0∞) * (E0 + E1 + E2 + E3) ≤
      ENNReal.ofReal (4 * (C0 + 64 * C1 + C2 + 64 * C3)) * R := by
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 64)] at h1 h3
  simp only [ENNReal.ofReal_ofNat] at h1 h3
  rw [mul_assoc] at h1 h3
  have e : ENNReal.ofReal (4 * (C0 + 64 * C1 + C2 + 64 * C3)) =
      4 * (ENNReal.ofReal C0 + 64 * ENNReal.ofReal C1 + ENNReal.ofReal C2 + 64 * ENNReal.ofReal C3) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    simp
  rw [e]
  calc (4 : ℝ≥0∞) * (E0 + E1 + E2 + E3)
      ≤ 4 * (ENNReal.ofReal C0 * R + 64 * (ENNReal.ofReal C1 * R) + ENNReal.ofReal C2 * R
          + 64 * (ENNReal.ofReal C3 * R)) := by gcongr
    _ = _ := by ring
