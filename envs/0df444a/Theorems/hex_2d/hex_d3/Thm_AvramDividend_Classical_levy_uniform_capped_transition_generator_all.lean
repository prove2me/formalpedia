-- Prove2me | Theorems.hex_2d.hex_d3.Thm_AvramDividend_Classical_levy_uniform_capped_transition_generator_all
-- name    : AvramDividend.Classical.levy_uniform_capped_transition_generator_all
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:37:08.318164+00:00
-- url     : https://prove2.me/theorems/2dd37679-3678-5e79-85ec-30db22238679
-- title:
--   Uniform discounted capped-test Levy generator expansion for all variation regimes and nonnegative discount
-- statement:
--   Uniform first-order transition expansion on positive compact bands for a smooth test vanishing on the negative half-line, without standing or variation assumptions, and allowing zero discount.
-- source:
--   Generalisation of proved 6713655c-edd0-5200-8624-20f536fafab4.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.levy_uniform_capped_transition_generator_all
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (q : ℝ) (hq : 0 ≤ q)
    (δ R : ℝ) (hδ : 0 < δ) (hδR : δ < R)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0) :
    let f : ℝ → ℝ := fun y => g (min y (R+1))
    ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ y ∈ Icc δ R,
      |Real.exp (-(q*h)) * (∫ ω, f (y + X.X h.toNNReal ω) ∂P) -
        g y - h*(X.generator g y - q*g y)| ≤ h*ε := by sorry
