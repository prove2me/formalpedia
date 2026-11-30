-- Prove2me | Theorems.hex_1e.hex_b9.Thm_AvramDividend_Classical_avram_locmoll_band_masked_generator_bias_vanish
-- name    : AvramDividend.Classical.avram_locmoll_band_masked_generator_bias_vanish
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:26:52.889964+00:00
-- url     : https://prove2.me/theorems/1eb9bc98-adbe-47be-abb8-d36439de3a51
-- title:
--   The expected masked full-cell source differs from the deterministic generator quadrature by a vanishing bias
-- statement:
--   The expected masked full-cell source differs from the deterministic generator quadrature by a vanishing bias
-- source:
--   Stopped capped generator expectation 1db59ad0-4a3e-4a32-9e08-578b51641e84

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_masked_generator_bias_vanish
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let f : ℝ → ℝ := fun y => g (min y (R + 1))
    let Raw : ℕ → Ω → ℝ := fun n ω =>
      let u : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q*(t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      ∑ i ∈ Finset.range (n+1), if u i < θ ω then
        E (u (i+1)) * f (x + X.X (u (i+1)) ω - rightLimit D (u i) ω) -
          E (u i) * f (Y (u i)) else 0
    let Drift : ℕ → Ω → ℝ := fun n ω =>
      let u : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      ∑ i ∈ Finset.range (n+1), if u i < θ ω then
        (T/((n : ℝ)+1)) * Real.exp (-(q*(u i : ℝ))) *
          (X.generator g (Y (u i)) - q*g (Y (u i))) else 0
    Tendsto (fun n => (∫ ω, Raw n ω ∂P) - (∫ ω, Drift n ω ∂P)) atTop (𝓝 0) := by sorry
