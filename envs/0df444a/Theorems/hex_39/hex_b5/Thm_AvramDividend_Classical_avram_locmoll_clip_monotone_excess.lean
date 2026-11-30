-- Prove2me | Theorems.hex_39.hex_b5.Thm_AvramDividend_Classical_avram_locmoll_clip_monotone_excess
-- name    : AvramDividend.Classical.avram_locmoll_clip_monotone_excess
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:45:11.46864+00:00
-- url     : https://prove2.me/theorems/39b53b9a-83af-4a34-ad37-d0383b1b0766
-- title:
--   Smooth flattening of a monotone excess before the cap
-- statement:
--   A nonnegative monotone excess, smooth in the positive interior and continuous at its upper cap, admits a concave smooth truncation that agrees below an interior threshold, is flat before the cap, and changes the excess by at most its remaining increase.
-- source:
--   Concave clipping construction with a separate constant-plateau case.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_clip_monotone_excess
    (e : ℝ → ℝ) (b c : ℝ) (hb : 0 < b) (hbc : b < c)
    (he : Monotone e) (hn : ∀ y, 0 ≤ e y)
    (hs : ContDiffOn ℝ 2 e (Ioo 0 c))
    (hc : ContinuousAt e c) (hflat : ∀ y ≥ c, e y = e c) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧ φ 0 = 0 ∧
      (∀ t, 0 ≤ deriv φ t ∧ deriv φ t ≤ 1) ∧
      (∀ t, iteratedDeriv 2 φ t ≤ 0) ∧
      (∀ u v, φ v - φ u ≤ deriv φ u * (v-u)) ∧
      ContDiffOn ℝ 2 (φ ∘ e) (Ioi 0) ∧
      (∀ y ≤ b, φ (e y) = e y) ∧
      (∀ y, 0 ≤ φ (e y) ∧ φ (e y) ≤ e y ∧
        e y - φ (e y) ≤ e c - e b) ∧
      (∃ d B : ℝ, b ≤ d ∧ d < c ∧ ∀ y ≥ d, φ (e y) = B) := by sorry
