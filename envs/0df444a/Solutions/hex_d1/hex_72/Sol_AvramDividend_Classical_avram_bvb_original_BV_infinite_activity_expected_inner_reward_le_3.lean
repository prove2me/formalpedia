-- Prove2me | solution 3 for AvramDividend.Classical.avram_bvb_original_BV_infinite_activity_expected_inner_reward_le
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-12T11:32:12.314207+00:00
-- url     : https://prove2.me/submissions/4f0d6662-db40-450b-9714-c9ec616483f8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Filtration
import Theorems.hex_03.hex_dd.Thm_AvramDividend_Classical_avram_bva39_original_BV_physical_signed_budget_positive_excess_mean_zero_limit
import Theorems.hex_0b.hex_a6.Thm_AvramDividend_Classical_avram_bva33_original_BV_infinite_activity_inner_cash_terminal_integrable
import Theorems.hex_ef.hex_3e.Thm_AvramDividend_Classical_avram_bva35_original_BV_strict_inner_cash_terminal_monotone
import Theorems.hex_09.hex_2f.Thm_AvramDividend_Classical_avram_p3_comp9_original_strict_cash_compensator_positive_excess_L1
import Theorems.hex_a8.hex_f6.Thm_AvramDividend_Classical_avram_bva36_physical_expected_upper_from_error
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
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
    (T : ℝ) (hT : 0 < T)
    (hInfinite : ¬ X.ν (Iio (0 : ℝ)) < ⊤) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
      (if (S : ℝ≥0∞) < ruinTime X x D ω then
        Real.exp (-(q * T)) * w (riskProcess X x D S ω) else 0)
    ∀ n : ℕ, (∫ ω, F n ω ∂P) ≤ w x := by
  letI : IsProbabilityMeasure P := X.isProbability
  intro δ S F n
  obtain ⟨N, hNI, hVan⟩ :=
    avram_bva39_original_BV_physical_signed_budget_positive_excess_mean_zero_limit
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_gen hw_grad
      x hx hxc D hD hw_nonneg hjump T hT hInfinite
  have hFI : ∀ m, Integrable (F m) P := by
    intro m
    exact avram_bva33_original_BV_infinite_activity_inner_cash_terminal_integrable
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_gen hw_grad
      x hx hxc D hD hw_nonneg hjump T hT hInfinite m
  have hIntN : ∀ m, Integrable (N m) P := fun m => (hNI m).1
  have hEx : ∀ m, Integrable
      (fun ω => max (F m ω - (w x + N m ω)) 0) P := by
    intro m
    have hi :=
      avram_p3_comp9_original_strict_cash_compensator_positive_excess_L1
        X hBV x C D hD w hw_cont hw_neg q hq T hT hw_nonneg
        (fun _ _ => 0) N (fun k => integrable_const (0 : ℝ))
        hIntN m
    simpa only [zero_add] using hi
  have hBudget : ∀ m, ∀ᵐ ω ∂P,
      F m ω ≤ w x + N m ω +
        max (F m ω - (w x + N m ω)) 0 := by
    intro m
    exact Filter.Eventually.of_forall (fun ω => by
      have hh : F m ω - (w x + N m ω) ≤
          max (F m ω - (w x + N m ω)) 0 := le_max_left _ _
      linarith)
  have hUpper : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m in atTop, (∫ ω, F m ω ∂P) ≤ w x + ε :=
    avram_bva36_physical_expected_upper_from_error
      P F N (fun m ω => F m ω - (w x + N m ω)) (w x)
      hFI hIntN hEx (fun m => (hNI m).2) hBudget hVan
  have hNear : ∀ ε : ℝ, 0 < ε →
      (∫ ω, F n ω ∂P) ≤ w x + ε := by
    intro ε hε
    obtain ⟨m, hnm, hMean⟩ :=
      ((eventually_ge_atTop n).and (hUpper ε hε)).exists
    have hMono : ∀ ω, F n ω ≤ F m ω :=
      avram_bva35_original_BV_strict_inner_cash_terminal_monotone
        X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_gen hw_grad
        x hx hxc D hD hw_nonneg hjump T hT hInfinite n m hnm
    have hIntegral : (∫ ω, F n ω ∂P) ≤ (∫ ω, F m ω ∂P) :=
      integral_mono_ae (hFI n) (hFI m)
        (Filter.Eventually.of_forall hMono)
    linarith
  by_contra hbad
  have hε : 0 < ((∫ ω, F n ω ∂P) - w x) / 2 := by linarith
  have hContradiction := hNear _ hε
  linarith
