-- Prove2me | Theorems.hex_3f.hex_d2.Thm_AvramDividend_Classical_avram_locmoll_top_smooth_sandwich
-- name    : AvramDividend.Classical.avram_locmoll_top_smooth_sandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:26:31.206402+00:00
-- url     : https://prove2.me/theorems/3fd25d25-07b2-5c70-addf-1ef79323ce13
-- title:
--   Smooth infinite-cap HJB subsolution with two-sided translation bounds
-- statement:
--   For an infinite-cap HJB candidate with separate generator and gradient inequalities, one-sided convolution gives a nonnegative globally smooth test function satisfying the generator and gradient inequalities above the smoothing strip, the dividend secant and strip-loss inequalities, and the pointwise sandwich between the original candidate translated by the strip width and the original candidate itself.
-- source:
--   Strengthens 2e269e44-0ec4-4d09-bac9-26533bf1d8ab; supporting 86a88792-93f3-4f00-b45d-6c5293c328a5.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_top_smooth_sandwich
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (w : ℝ → ℝ)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y})
    (hw_gen : ∀ y : ℝ, 0 < y →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → 1 ≤ deriv w y)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ,
      ContDiff ℝ 2 g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ y ≤ 0, g y = 0) ∧
      (∀ y, δ ≤ y → 1 ≤ deriv g y) ∧
      (∀ y, δ ≤ y → X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0) ∧
      (∀ a b : ℝ, δ ≤ b → b ≤ a → a - b ≤ g a - g b) ∧
      (∀ a b : ℝ, 0 ≤ b → b ≤ a → a - b ≤ g a - g b + δ) ∧
      (∀ y : ℝ, w (y - δ) ≤ g y ∧ g y ≤ w y) := by sorry
