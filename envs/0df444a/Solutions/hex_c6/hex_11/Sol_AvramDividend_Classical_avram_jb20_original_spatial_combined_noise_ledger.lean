-- Prove2me | solution 1 for AvramDividend.Classical.avram_jb20_original_spatial_combined_noise_ledger
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-11T08:21:06.183006+00:00
-- url     : https://prove2.me/submissions/41971f93-367b-4ea6-a831-aa7a9c44f918
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Stopping
import Theorems.hex_32.hex_f6.Thm_AvramDividend_Classical_avram_jb21_original_spatial_conditional_budget
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- Recover a centred original-filtration noise from the actual
stopped reward using its conditional expectation. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (hσ : X.σ ≠ 0)
    (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ)
    (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w
      {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      1 ≤ deriv w y)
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
    (n : ℕ) (hn : 0 < n) (ρ : Ω → ℝ≥0)
    (hρstop : IsStoppingTime 𝓕.rightCont
      (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hρbound : ∀ ω, ρ ω ≤ (n : ℝ≥0))
    (hρclip : ∀ ω, ρ ω ≤
      (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hFiniteActivity : X.ν (Iio (0 : ℝ)) ≠ ⊤)
    (hCfinite : C ≠ ⊤)
    (κ : ℕ → Ω → ℝ≥0)
    (hκexact : ∀ k ω, κ k ω =
      (min (ρ ω : ℝ≥0∞)
        (twoSidedExitUpTime X ((k : ℝ) + 1) ω)).toNNReal)
    (hκstop : ∀ k, IsStoppingTime 𝓕.rightCont
      (fun ω => (κ k ω : WithTop ℝ≥0)))
    (H : ℕ → Ω → ℝ)
    (hHsource : ∀ k ω, H k ω =
      Real.exp (-(q * (κ k ω : ℝ))) *
        w (if κ k ω = 0 ∨
              (κ k ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (κ k ω) ω - rightLimit D (κ k ω) ω
          else riskProcess X x D (κ k ω) ω) +
      (∫⁻ s in paymentTimes (ruinTime X x D ω) ∩ Iic (κ k ω : ℝ),
        ENNReal.ofReal (Real.exp (-(q * s)))
        ∂(dividendMeasure D ω)).toReal) :
    ∀ (A : Set Ω), MeasurableSet[𝓕.rightCont 0] A →
      ∀ k, Integrable (H k) P ∧
        ∃ M B : Ω → ℝ,
          Integrable M P ∧
          P[M | 𝓕.rightCont 0] =ᵐ[P] 0 ∧
          (∀ᵐ ω ∂(P.restrict (A ∩ {η : Ω | κ k η ≠ 0})),
            B ω ≤ 0) ∧
          (∀ᵐ ω ∂(P.restrict (A ∩ {η : Ω | κ k η ≠ 0})),
            H k ω ≤ w x + M ω + B ω) := by
  classical
  letI : IsProbabilityMeasure P := X.isProbability
  intro A hA k
  obtain ⟨hHI, hConditional⟩ := avram_jb21_original_spatial_conditional_budget
    X hX hBV hν hσ q hq w C hC hw0 hw_cont hw_neg hw_smooth
    hw_gen hw_grad x hx hxc D hD hw_nonneg hjump n hn
    ρ hρstop hρbound hρclip hFiniteActivity hCfinite
    κ hκexact hκstop H hHsource A hA k
  let m := 𝓕.rightCont 0
  have hCI : Integrable (P[H k | m]) P := integrable_condExp
  have hSub : P[H k - P[H k | m] | m] =ᵐ[P]
      P[H k | m] - P[P[H k | m] | m] :=
    condExp_sub hHI hCI m
  have hId : P[P[H k | m] | m] =ᵐ[P] P[H k | m] :=
    condExp_condExp_of_le le_rfl ((𝓕.rightCont).le 0)
  have hZero : P[H k - P[H k | m] | m] =ᵐ[P] 0 := by
    filter_upwards [hSub, hId] with ω hs hi
    change P[H k - P[H k | m] | m] ω = (0 : ℝ)
    rw [hs]
    simp only [Pi.sub_apply, hi, sub_self]
  refine ⟨hHI, (fun ω => H k ω - P[H k | m] ω),
    (fun ω => P[H k | m] ω - w x),
    hHI.sub hCI, hZero, ?_, ?_⟩
  · filter_upwards [hConditional] with ω hh
    exact sub_nonpos.mpr hh
  · exact Filter.Eventually.of_forall (fun ω => by dsimp; linarith)
