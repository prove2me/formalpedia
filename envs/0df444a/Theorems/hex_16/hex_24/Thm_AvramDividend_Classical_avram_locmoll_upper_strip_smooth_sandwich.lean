-- Prove2me | Theorems.hex_16.hex_24.Thm_AvramDividend_Classical_avram_locmoll_upper_strip_smooth_sandwich
-- name    : AvramDividend.Classical.avram_locmoll_upper_strip_smooth_sandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:15:25.88361+00:00
-- url     : https://prove2.me/theorems/1624bc70-c314-55ad-b531-c9c0855022c4
-- title:
--   Smooth convolution sandwich with a uniformly bounded upper-strip generator residual
-- statement:
--   A monotone nonnegative candidate with unit secant lower bound and a uniformly bounded upper-strip generator residual admits a globally C2 convolution sandwich retaining the same residual bound and the lower strip dividend loss.
-- source:
--   Combines proved upper-strip convolution and regularisation.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_upper_strip_smooth_sandwich
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (V : ℝ → ℝ) (b K : ℝ) (hK : 0 ≤ K)
    (hVmono : Monotone V) (hVnonneg : ∀ y, 0 ≤ V y)
    (hVzero : ∀ y < 0, V y = 0)
    (hVsec : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v-u ≤ V v-V u)
    (hw_smooth : ContDiffOn ℝ 2 V (Ioi 0))
    (hw_gen : ∀ y : ℝ, 0 < y → X.generator V y-q*V y ≤ if y ≤ b then 0 else K)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ,
      ContDiff ℝ 2 g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ y ≤ 0, g y = 0) ∧
      (∀ y, δ ≤ y → 1 ≤ deriv g y) ∧
      (∀ y, δ ≤ y → X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ if y ≤ b then 0 else K) ∧
      (∀ a b : ℝ, δ ≤ b → b ≤ a → a - b ≤ g a - g b) ∧
      (∀ a b : ℝ, 0 ≤ b → b ≤ a → a - b ≤ g a - g b + δ) ∧
      (∀ y : ℝ, V (y - δ) ≤ g y ∧ g y ≤ V y) := by sorry
