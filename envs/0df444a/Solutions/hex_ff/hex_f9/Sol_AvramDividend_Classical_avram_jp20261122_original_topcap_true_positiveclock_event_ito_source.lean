-- Prove2me | solution 1 for AvramDividend.Classical.avram_jp20261122_original_topcap_true_positiveclock_event_ito_source
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-22T20:42:16.144317+00:00
-- url     : https://prove2.me/submissions/f84f8583-404c-486f-9f32-a7cace7635df
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_24.hex_2c.Thm_AvramDividend_Classical_avram_freshD_original_mixed_finitecap_fullmark_gaussian_physical_positive_excess
import Theorems.hex_6e.hex_2f.Thm_AvramDividend_Classical_avram_freshD_fullmark_gaussian_eventwise_positive_excess_budget
import Theorems.hex_bc.hex_e6.Thm_AvramDividend_Classical_avram_ubv_finite12_positive_clock_initial_measurable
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
    (hTop : C = ⊤) :
    ∀ (A : Set Ω), MeasurableSet[𝓕.rightCont 0] A →
      (∫ ω in A ∩ {η : Ω | σ η ≠ 0}, F ω ∂P) ≤
        w x * (P (A ∩ {η : Ω | σ η ≠ 0})).toReal := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  have hApprox : ∀ (B : Set Ω), MeasurableSet[𝓕.rightCont 0] B →
      ∀ ε : ℝ, 0 < ε →
      ∃ (G J : Ω → ℝ),
        IntegrableOn G B P ∧ IntegrableOn J B P ∧
        (∫ ω in B, G ω ∂P) = 0 ∧
        (∫ ω in B, J ω ∂P) = 0 ∧
        IntegrableOn (fun ω => max (F ω - w x - G ω - J ω) 0) B P ∧
        (∫ ω in B, max (F ω - w x - G ω - J ω) 0 ∂P) ≤ ε := by
    intro B hB ε hε
    obtain ⟨_, _, _, _, _, _, G, _, _, _, _, _, _,
        hGI, hJI, hGzero, hJzero, hExInt, hExLe⟩ :=
      avram_freshD_original_mixed_finitecap_fullmark_gaussian_physical_positive_excess
        X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg hw_smooth
        hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
        n hn σ hσstop hσbound hσclip F hFsource hFI hFiniteActivity
        B hB ε hε
    exact ⟨G, _, hGI, hJI, hGzero, hJzero, hExInt, hExLe⟩
  have hAll := avram_freshD_fullmark_gaussian_eventwise_positive_excess_budget
    (𝓕 := 𝓕) F (w x) hFI hApprox
  intro A hA
  exact hAll (A ∩ {η : Ω | σ η ≠ 0})
    (hA.inter (avram_ubv_finite12_positive_clock_initial_measurable σ hσstop))
