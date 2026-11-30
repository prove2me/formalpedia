-- Prove2me | Theorems.hex_46.hex_48.Thm_AvramDividend_Classical_avram_locmoll_shifted_band_generator_occupation_bound
-- name    : AvramDividend.Classical.avram_locmoll_shifted_band_generator_occupation_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:17:53.141041+00:00
-- url     : https://prove2.me/theorems/4648a74b-15ad-5168-8222-b5bb8a0358bb
-- title:
--   Signed stopped generator bounded by the original upper-strip occupation after capital translation
-- statement:
--   For a capital-shifted stopped dividend strategy, a signed discounted generator bounded above by K times the upper-strip indicator contributes at most K times the expected original book-reserve occupation above the correspondingly translated threshold. The original and shifted left reserves agree up to the capital shift at almost every positive time before the clock.
-- source:
--   Combines 641eb127, 06dc12b5 and b4407263 with finite horizon product measurability.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_shifted_band_generator_occupation_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (Y : SpectrallyNegativeLevy P 𝓕.rightCont) (hYX : Y.X = X.X)
    (x e q : ℝ) (hq : 0 ≤ q)
    (D E : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (hE : IsAdmissibleLe Y (x+e) ⊤ E)
    (n : ℕ) (θ : Ω → ℝ≥0) (hθ : ∀ ω, θ ω ≤ (n : ℝ≥0))
    (hEq : ∀ ω t, t ≤ θ ω → E t ω = D t ω)
    (δ R : ℝ) (hδ : 0 < δ) (hδR : δ < R)
    (hprefix : ∀ ω t, t < θ ω →
      x+e+Y.X t ω-rightLimit E t ω ∈ Icc δ R)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (hZero : ∀ y ≤ 0, g y = 0)
    (b K : ℝ) (hK : 0 ≤ K)
    (hGen : ∀ y ≥ δ, Y.generator g y-q*g y ≤ if y ≤ b then 0 else K) :
    let G : Ω → ℝ := fun ω => ∫ t in Ioc (0:ℝ) (θ ω : ℝ),
      Real.exp (-(q*t)) *
        (Y.generator g (Function.leftLim
          (fun s : ℝ≥0 => x+e+Y.X s ω-rightLimit E s ω) t.toNNReal) -
          q*g (Function.leftLim
          (fun s : ℝ≥0 => x+e+Y.X s ω-rightLimit E s ω) t.toNNReal))
    Integrable G P →
      (∫ ω, G ω ∂P) ≤ K*(∫ ω, ∫ t in Ioo (0:ℝ) (n:ℝ),
        if b-e < riskProcess X x D t.toNNReal ω then (1:ℝ) else 0 ∂volume ∂P) := by sorry
