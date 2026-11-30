-- Prove2me | solution 41 for AvramDividend.Classical.admissible_cap_truncated_dividendValue_le_bounded_variation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-18T07:16:11.364328+00:00
-- url     : https://prove2.me/submissions/0f3569ab-0920-467e-a293-2768b07671ac

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Tactic.Linarith
import Theorems.hex_b3.hex_11.Thm_AvramDividend_Classical_avram_wave3_04_allCap_admissible_initial_capital_nonneg
import Theorems.hex_ce.hex_f3.Thm_AvramDividend_Classical_avram_p3_g2_original_strict_preruin_prepayment_C1_nonnegative_from_closed_cap
import Theorems.hex_1f.hex_ba.Thm_AvramDividend_Classical_avram_p3_g2_original_zero_or_strict_preruin_C1_canonical_hjump_without_standing
import Theorems.hex_ef.hex_7e.Thm_AvramDividend_Classical_admissible_cap_truncated_bv_stochastic_core_positive_cap
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false
/-- Original BV cap bound: the HJB maximum gives each signed source inequality. -/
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
  have hgen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧
        X.generator w y - q * w y ≤ 0 := by
    intro y hy hcy
    obtain ⟨hI, hMax⟩ := hw_hjb y hy hcy
    refine ⟨hI, ?_⟩
    have h := le_max_left (X.generator w y - q * w y) (1 - deriv w y)
    rw [hMax] at h
    exact h
  have hgrad : ∀ y : ℝ, 0 < y →
      ENNReal.ofReal y < C → 1 ≤ deriv w y := by
    intro y hy hcy
    have hMax := (hw_hjb y hy hcy).2
    have h := le_max_right (X.generator w y - q * w y) (1 - deriv w y)
    rw [hMax] at h
    linarith
  have hn :=
    avram_p3_g2_original_strict_preruin_prepayment_C1_nonnegative_from_closed_cap
      X C hC w hw_cont hw0 hw_smooth hgrad x D hD
  have hj :=
    avram_p3_g2_original_zero_or_strict_preruin_C1_canonical_hjump_without_standing
      X C hC w hw_cont hw_smooth hgrad x hxc D hD
  exact admissible_cap_truncated_bv_stochastic_core_positive_cap
    X hX hBV q hq w C hC hw_cont hw0 hw_neg
    hw_smooth hgen hgrad x hx hxc D hD hn hj T hT
