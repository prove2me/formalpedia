-- Prove2me | Theorems.hex_21.hex_2e.Thm_AvramDividend_Classical_avram_locmoll_concave_transform_generator_upper
-- name    : AvramDividend.Classical.avram_locmoll_concave_transform_generator_upper
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:16:50.575137+00:00
-- url     : https://prove2.me/theorems/212e0843-e4ae-5e34-a1e6-beb68254474f
-- title:
--   Lévy generator comparison under a smooth concave transform of the difference of two payoffs
-- statement:
--   The discounted Lévy generator of l plus a smooth concave transform of w minus l is bounded above by the affine combination of the discounted generators of w and l, with weight equal to the derivative of the transform. The nonpositive second derivative contributes a nonpositive Gaussian term, the supporting tangent bounds the jump remainder, and a nonnegative value of the transform at zero gives the discount inequality.
-- source:
--   Supporting 46ab1baa-0902-40ab-a949-c107350c775b; smooth concave clipping of the excess above the dividend slope.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_concave_transform_generator_upper
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 ≤ q) (w l φ : ℝ → ℝ) (y : ℝ)
    (hw : ContDiffAt ℝ 2 w y) (hl : ContDiffAt ℝ 2 l y)
    (hφ : ContDiff ℝ 2 φ) (hφ0 : 0 ≤ φ 0)
    (htan : ∀ u v : ℝ, φ v - φ u ≤ deriv φ u * (v - u))
    (hφ2 : ∀ u : ℝ, iteratedDeriv 2 φ u ≤ 0)
    (hwI : X.GeneratorIntegrable w y) (hlI : X.GeneratorIntegrable l y)
    (hVI : X.GeneratorIntegrable (fun t => l t + φ (w t - l t)) y) :
    let V : ℝ → ℝ := fun t => l t + φ (w t - l t)
    let a := deriv φ (w y - l y)
    X.generator V y - q * V y ≤
      a * (X.generator w y - q * w y) + (1 - a) * (X.generator l y - q * l y) := by sorry
