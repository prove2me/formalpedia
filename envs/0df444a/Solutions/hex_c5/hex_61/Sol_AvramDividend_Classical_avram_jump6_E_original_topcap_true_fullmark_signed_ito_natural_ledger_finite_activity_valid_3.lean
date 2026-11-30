-- Prove2me | solution 3 for AvramDividend.Classical.avram_jump6_E_original_topcap_true_fullmark_signed_ito_natural_ledger_finite_activity_valid
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-19T00:39:36.793239+00:00
-- url     : https://prove2.me/submissions/332cd24a-9495-4909-9a3d-206b7cf4c767
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

import Theorems.hex_b9.hex_8d.Thm_AvramDividend_Classical_avram_jump6_E_original_finiteactivity_ruinclipped_stop_F0_bound
import Theorems.hex_6b.hex_7a.Thm_AvramDividend_Classical_avram_wave7_08_source_truncated_clock_nnreal_bounds
import Theorems.hex_f0.hex_d9.Thm_AvramDividend_Classical_avram_p4_f7_original_uniform_clock_budget_implies_natural_L1
import Theorems.hex_8e.hex_ac.Thm_AvramDividend_Classical_avram_p4_f11_integrable_expected_budget_to_five_signed_witnesses
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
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
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (W Cash Term : Ω → ℝ)
    (hW : ∀ ω, W ω = if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω
      then x + X.X (τ ω) ω - rightLimit D (τ ω) ω
      else riskProcess X x D (τ ω) ω)
    (hCash : ∀ ω, Cash ω = (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s))) ∂(dividendMeasure D ω)).toReal)
    (hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
    (hTermMeas : AEStronglyMeasurable Term P)
    (hCashI : Integrable Cash P)
    (hTop : C = ⊤)
    (hActivity : X.ν (Iio (0 : ℝ)) ≠ ⊤) :
    ∃ Mc Ms Ml G R : Ω → ℝ,
      Integrable Mc P ∧ Integrable Ms P ∧ Integrable Ml P ∧
      (∫ ω, Mc ω ∂P) = 0 ∧
      (∫ ω, Ms ω ∂P) = 0 ∧
      (∫ ω, Ml ω ∂P) = 0 ∧
      (∀ᵐ ω ∂P, G ω ≤ 0) ∧
      (∀ᵐ ω ∂P, R ω ≤ 0) ∧
      (∀ᵐ ω ∂P, Term ω + Cash ω ≤
        w x + Mc ω + Ms ω + Ml ω + G ω + R ω) := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  have hτbound : ∀ ω, τ ω ≤ (n : ℝ≥0) := by
    intro ω
    rw [hτeq ω]
    exact (avram_wave7_08_source_truncated_clock_nnreal_bounds
      X x D n).2.1 ω
  have hUniform :
      ∀ (σ : ℕ → Ω → ℝ≥0) (F : ℕ → Ω → ℝ),
        (∀ k, IsStoppingTime 𝓕.rightCont
          (fun ω => (σ k ω : WithTop ℝ≥0))) →
        (∀ k ω, σ k ω ≤ τ ω) →
        (∀ k ω, F k ω =
          Real.exp (-(q * (σ k ω : ℝ))) *
            w (if σ k ω = 0 ∨
                  (σ k ω : ℝ≥0∞) < ruinTime X x D ω then
                x + X.X (σ k ω) ω - rightLimit D (σ k ω) ω
              else riskProcess X x D (σ k ω) ω) +
          (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (σ k ω : ℝ),
            ENNReal.ofReal (Real.exp (-(q * s)))
            ∂(dividendMeasure D ω)).toReal) →
        (∀ k, Integrable (F k) P) →
        ∀ k, (∫ ω, F k ω ∂P) ≤ w x := by
    intro σ F hσstop hσle hFsource hFI k
    have hσbound : ∀ ω, σ k ω ≤ (n : ℝ≥0) :=
      fun ω => (hσle k ω).trans (hτbound ω)
    have hσclip : ∀ ω, σ k ω ≤
        (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal := by
      intro ω; rw [← hτeq ω]
      exact hσle k ω
    have hCond : ∀ᵐ ω ∂P,
        condExp (𝓕.rightCont 0) P (F k) ω ≤ w x :=
      avram_jump6_E_original_finiteactivity_ruinclipped_stop_F0_bound
        X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg
        hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
        n hn (σ k) (hσstop k) hσbound hσclip
        (F k) (hFsource k)
        (hFI k) hActivity
    calc
      (∫ ω, F k ω ∂P) =
          ∫ ω, condExp (𝓕.rightCont 0) P (F k) ω ∂P := by
        symm
        exact integral_condExp (𝓕.rightCont.le 0)
      _ ≤ ∫ ω, (w x : ℝ) ∂P := by
        exact integral_mono_ae integrable_condExp (integrable_const _) hCond
      _ = w x := by simp
  obtain ⟨hTermI, hMean⟩ :=
    avram_p4_f7_original_uniform_clock_budget_implies_natural_L1
      X hX hBV q hq w C hC hw0 hw_cont hw_neg
      hw_smooth hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      n hn τ hτeq hτmeas hτstop W Cash Term
      hW hCash hTerm hTermMeas hCashI hUniform
  exact avram_p4_f11_integrable_expected_budget_to_five_signed_witnesses
    X (fun ω => Term ω + Cash ω) (w x) (hTermI.add hCashI) hMean
