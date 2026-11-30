-- Prove2me | solution 1 for AvramDividend.Classical.avram_mix_fin18_finite_cap_original_eventwise_budget
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-10T01:01:47.283459+00:00
-- url     : https://prove2.me/submissions/3295841f-0be3-4593-a39d-d482598782e9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_cc.hex_78.Thm_AvramDividend_Classical_avram_mix_fin18_finite_cap_positive_clock_eventwise_budget
import Theorems.hex_8e.hex_85.Thm_AvramDividend_Classical_avram_ubv_jump11_initial_event_positive_clock_partition
import Theorems.hex_bc.hex_e6.Thm_AvramDividend_Classical_avram_ubv_finite12_positive_clock_initial_measurable
import Theorems.hex_58.hex_1f.Thm_AvramDividend_Classical_avram_ubv_loc6_original_zero_clock_exact_physical_F_le
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (hσ : X.σ ≠ 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n)
    (σ : Ω → ℝ≥0)
    (hσstop : IsStoppingTime 𝓕.rightCont
      (fun ω => (σ ω : WithTop ℝ≥0)))
    (hσbound : ∀ ω, σ ω ≤ (n : ℝ≥0))
    (hσclip : ∀ ω, σ ω ≤
      (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (F : Ω → ℝ)
    (hFsource : ∀ ω, F ω =
      Real.exp (-(q * (σ ω : ℝ))) *
        w (if σ ω = 0 ∨
              (σ ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (σ ω) ω - rightLimit D (σ ω) ω
          else riskProcess X x D (σ ω) ω) +
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (σ ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s)))
        ∂(dividendMeasure D ω)).toReal)
    (hFI : Integrable F P)
    (hFiniteActivity : X.ν (Iio (0 : ℝ)) ≠ ⊤)
    (hCfinite : C ≠ ⊤) :
    ∀ A : Set Ω, MeasurableSet[𝓕.rightCont 0] A →
      (∫ ω in A, F ω ∂P) ≤ w x * (P A).toReal := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  have hPos :
      MeasurableSet[𝓕.rightCont 0] {ω : Ω | σ ω ≠ 0} :=
    avram_ubv_finite12_positive_clock_initial_measurable σ hσstop
  have hZeroMeas :
      MeasurableSet[𝓕.rightCont 0] {ω : Ω | σ ω = 0} := by
    simpa only [Set.compl_setOf, not_not] using hPos.compl
  have hZeroPoint :
      ∀ ω ∈ {ω : Ω | σ ω = 0}, F ω ≤ w x := by
    intro ω hω
    exact avram_ubv_loc6_original_zero_clock_exact_physical_F_le
      X x q w C D hD hjump (fun _ : ℕ => σ) (fun _ : ℕ => F)
      (by intro k ω; exact hFsource ω) 0 ω hω
  have hPositive :
      ∀ A : Set Ω, MeasurableSet[𝓕.rightCont 0] A →
        (∫ ω in A ∩ {ω : Ω | σ ω ≠ 0}, F ω ∂P) ≤
          w x * (P (A ∩ {ω : Ω | σ ω ≠ 0})).toReal :=
    avram_mix_fin18_finite_cap_positive_clock_eventwise_budget
      X hX hBV hν hσ q hq w C hC hw0 hw_cont
      hw_neg hw_smooth hw_gen hw_grad x hx hxc D hD
      hw_nonneg hjump n hn σ hσstop hσbound hσclip
      F hFsource hFI hFiniteActivity hCfinite
  exact avram_ubv_jump11_initial_event_positive_clock_partition
    (𝓕.rightCont 0) ((𝓕.rightCont).le 0)
    {ω : Ω | σ ω = 0} hZeroMeas F hFI (w x) hZeroPoint
    (by
      intro A hA
      simpa only [Set.compl_setOf] using hPositive A hA)
