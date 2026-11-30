-- Prove2me | solution 1 for AvramDividend.Classical.avram_p3_g_localise_original_BV_strict_survival_postpayment_expected_le_preterminal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-04T17:09:41.255677+00:00
-- url     : https://prove2.me/submissions/4b6d477f-872b-4f40-a4d5-43154b14ce4d

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_d0.hex_86.Thm_AvramDividend_Classical_avram_p3_bv_original_strict_preterminal_L1
import Theorems.hex_cf.hex_0e.Thm_AvramDividend_Classical_avram_p3_g_localise_original_strict_survival_postpayment_terminal_nonnegative_dominated
import Theorems.hex_51.hex_10.Thm_AvramDividend_Classical_avram_p3_g_localise_original_BV_strict_survival_postpayment_terminal_L1
import Theorems.hex_30.hex_32.Thm_AvramDividend_Classical_local_verification_candidate_borel_and_postPayment_adapted
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- Expected original BV post-dividend stopped terminal remains below
the exactly matched pre-dividend terminal at each deterministic time. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation)
    (hXzero : ∀ ω, X.X 0 ω = 0) (hfinite : IsFiniteMeasure P)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0)
    (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y : ℝ, y < 0 → w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_grad : ∀ y : ℝ, 0 < y →
      ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (q : ℝ)
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω -
            (rightLimit D t ω - D t ω)))
    (S : ℝ≥0) :
    (∫ ω,
      (if (S : ℝ≥0∞) < ruinTime X x D ω then
        Real.exp (-(q * (S : ℝ))) *
          w (x + X.X S ω - rightLimit D S ω)
      else 0) ∂P) ≤
    (∫ ω,
      (if (S : ℝ≥0∞) < ruinTime X x D ω then
        Real.exp (-(q * (S : ℝ))) *
          w (riskProcess X x D S ω)
      else 0) ∂P) := by
  have hPost :=
    avram_p3_g_localise_original_BV_strict_survival_postpayment_terminal_L1
      X hBV hXzero hfinite w C hC hw0 hw_cont hw_neg
      hw_smooth hw_grad x hx hxc D hD q hjump S
  have hPre :=
    avram_p3_bv_original_strict_preterminal_L1
      X hBV hXzero hfinite x D hD.1.1 w hw_cont hw_neg q S
  apply integral_mono hPost hPre
  intro ω
  exact
    (avram_p3_g_localise_original_strict_survival_postpayment_terminal_nonnegative_dominated
      X w C hC hw0 hw_cont hw_neg hw_smooth hw_grad
      x hx hxc D hD q hjump ω S).2
