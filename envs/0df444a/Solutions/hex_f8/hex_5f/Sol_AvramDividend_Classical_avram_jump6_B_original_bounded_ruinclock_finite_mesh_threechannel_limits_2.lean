-- Prove2me | solution 2 for AvramDividend.Classical.avram_jump6_B_original_bounded_ruinclock_finite_mesh_threechannel_limits
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:30:02.713481+00:00
-- url     : https://prove2.me/submissions/2328778b-ca91-4634-84fd-3f4fc3fd997d

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_cc.hex_1b.Thm_AvramDividend_Classical_avram_jump6_B_original_natural_ruinclock_strong_ito_component_witness
open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_hjb : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧
        max (X.generator w y - q * w y) (1 - deriv w y) = 0)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hxpos : 0 < x)
    (k : ℕ) (hk : 0 < k)
    (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω =
      (min (ruinTime X x D ω) (k : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont
      (fun ω => (τ ω : WithTop ℝ≥0)))
    (W Cash Term : Ω → ℝ)
    (hW : ∀ ω, W ω = if τ ω = 0 ∨
      (τ ω : ℝ≥0∞) < ruinTime X x D ω
      then x + X.X (τ ω) ω - rightLimit D (τ ω) ω
      else riskProcess X x D (τ ω) ω)
    (hCash : ∀ ω, Cash ω = (∫⁻ s in
      paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * s)))
        ∂(dividendMeasure D ω)).toReal)
    (hTerm : ∀ ω, Term ω = Real.exp (-(q * (τ ω : ℝ))) * w (W ω))
    (hCashI : Integrable Cash P) :
    ∃ (Mseq Gseq Hseq : ℕ → Ω → ℝ)
      (Mc Ms Ml G H : Ω → ℝ),
      Integrable Mc P ∧ Integrable Ms P ∧ Integrable Ml P ∧
      Integrable G P ∧ Integrable H P ∧
      (∫ ω, Mc ω ∂P) = 0 ∧
      (∫ ω, Ms ω ∂P) = 0 ∧
      (∫ ω, Ml ω ∂P) = 0 ∧
      (∀ᵐ ω ∂P, ∀ j : ℕ,
        Term ω + Cash ω ≤ w x + Mseq j ω + Gseq j ω + Hseq j ω) ∧
      (∀ᵐ ω ∂P, ∀ j : ℕ, Gseq j ω + Hseq j ω ≤ 0) ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun j => Mseq j ω) atTop (𝓝 (Mc ω + Ms ω + Ml ω)) ∧
        Tendsto (fun j => Gseq j ω) atTop (𝓝 (G ω)) ∧
        Tendsto (fun j => Hseq j ω) atTop (𝓝 (H ω))) := by
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨M, G, H, hM, hG, hH, hz, hs, hu⟩ := avram_jump6_B_original_natural_ruinclock_strong_ito_component_witness X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_hjb x hx hxc D hD hxpos k hk τ hτeq hτmeas hτstop W Cash Term hW hCash hTerm hCashI
  refine ⟨fun _ => M, fun _ => G, fun _ => H, M, fun _ => 0, fun _ => 0, G, H, hM, integrable_const _, integrable_const _, hG, hH, hz, by simp, by simp, ?_, ?_, ?_⟩
  · filter_upwards [hu] with ω hh
    exact fun _ => hh
  · filter_upwards [hs] with ω hh
    exact fun _ => hh
  · apply Filter.Eventually.of_forall
    intro ω
    simp only [add_zero]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
