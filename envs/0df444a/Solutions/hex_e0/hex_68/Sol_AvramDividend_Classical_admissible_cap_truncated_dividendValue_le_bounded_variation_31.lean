-- Prove2me | solution 31 for AvramDividend.Classical.admissible_cap_truncated_dividendValue_le_bounded_variation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-05T20:07:16.307168+00:00
-- url     : https://prove2.me/submissions/ae383419-a9f0-41d3-89f8-8eb9a33a4e36

import Mathlib.Probability.Process.Filtration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_d3.hex_07.Thm_AvramDividend_Classical_local_verification_stochastic_core_side_conditions
import Theorems.hex_ef.hex_7e.Thm_AvramDividend_Classical_admissible_cap_truncated_bv_stochastic_core_positive_cap

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

/- The canonical BV stopped cash bound subsumes the secondary stochastic adapter. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧
        max (X.generator w y - q * w y) (1 - deriv w y) = 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T) :
    (∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) ∂P) ≤
      ENNReal.ofReal (w x) := by
  have hSmooth :
      (¬ X.BoundedVariation →
        ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) ∧
      (X.BoundedVariation →
        ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) := by
    constructor
    · intro h
      exact False.elim (h hBV)
    · intro _
      exact hw_smooth
  obtain ⟨hGen, hGrad, hNonneg, hJump⟩ :=
    local_verification_stochastic_core_side_conditions
      X q w C hw_cont hw0 hSmooth hw_hjb x hxc D hD
  exact admissible_cap_truncated_bv_stochastic_core_positive_cap
    X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
    hGen hGrad x hx hxc D hD hNonneg hJump T hT
