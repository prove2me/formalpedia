-- Prove2me | solution 4 for AvramDividend.Classical.avram_bvb_original_BV_uniform_expected_cash_terminal_positive_gap_vanishes
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-14T10:39:23.315305+00:00
-- url     : https://prove2.me/submissions/3e05c1ec-c334-4002-9b06-5962bf0476cc
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_24.hex_92.Thm_AvramDividend_Classical_avram_p3_grid3_strict_prefix_margin_sequence
import Theorems.hex_62.hex_11.Thm_AvramDividend_Classical_avram_redux6_bv_single_clock_top_cap_expected_budget
import Theorems.hex_b1.hex_95.Thm_AvramDividend_Classical_avram_bv_finitecap_original_strict_physical_expected_cash_budget
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
        w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 < T) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
      (if (S : ℝ≥0∞) < ruinTime X x D ω then
        Real.exp (-(q * T)) * w (riskProcess X x D S ω)
      else 0)
    Tendsto (fun n => max ((∫ ω, F n ω ∂P) - w x) 0)
      atTop (𝓝 (0 : ℝ)) := by
  classical
  intro δ S F
  obtain ⟨hδpos, hδle, _, _⟩ :=
    avram_p3_grid3_strict_prefix_margin_sequence T hT
  have hMean : ∀ n, (∫ ω, F n ω ∂P) ≤ w x := by
    intro n
    by_cases hTop : C = ⊤
    · have hSource :=
        avram_redux6_bv_single_clock_top_cap_expected_budget
          X hX hBV q hq w C hC hw_cont hw0 hw_neg
          hw_smooth hw_gen hw_grad x hx hxc D hD
          hw_nonneg hjump T hT.le hT hTop (T - δ n)
          (sub_nonneg.mpr (hδle n)) (sub_lt_self T (hδpos n))
      simpa only [F, δ, S] using hSource
    · have hSource :=
        avram_bv_finitecap_original_strict_physical_expected_cash_budget
          X hX hBV q hq w C hC hw_cont hw0 hw_neg
          hw_smooth hw_gen hw_grad x hx hxc D hD
          hw_nonneg hjump T hT hTop
      simpa only [F, δ, S] using hSource n
  have hZero : ∀ n, max ((∫ ω, F n ω ∂P) - w x) 0 = 0 := by
    intro n
    exact max_eq_right (sub_nonpos.mpr (hMean n))
  simpa only [hZero] using (tendsto_const_nhds (x := (0 : ℝ)))
