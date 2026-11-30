-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_clock_terminal_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T09:05:12.497482+00:00
-- url     : https://prove2.me/submissions/21207a2d-7879-4971-9d62-38159dbb7773

import Mathlib
import Theorems.hex_2e.hex_d6.Thm_AvramDividend_Classical_avram_gledger74_measurable_original_clipped_NNReal_clock_to_real
import Theorems.hex_06.hex_43.Thm_AvramDividend_Classical_avram_wave6_06_original_ruin_piecewise_book_postpayment_terminal_measurable
import Theorems.hex_0f.hex_a8.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_prepost
import Theorems.hex_f1.hex_bb.Thm_AvramDividend_Classical_avram_locmoll_band_prepayment_upper
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    Integrable Term P := by 
  classical
  dsimp only
  let W : Ω → ℝ := fun ω => if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω
      then x + X.X (θ ω) ω - rightLimit D (θ ω) ω
      else riskProcess X x D (θ ω) ω
  haveI : IsProbabilityMeasure P := X.isProbability
  have hW : Measurable W := avram_wave6_06_original_ruin_piecewise_book_postpayment_terminal_measurable X x D hD.1.1 θ hstop W (fun _ => rfl)
  have hθ : Measurable (fun ω => (θ ω : ℝ)) := by
    convert avram_gledger74_measurable_original_clipped_NNReal_clock_to_real θ hstop.measurable' T.toNNReal using 1
    funext ω
    rw [min_eq_right (hθle ω)]
  have hE : Measurable (fun ω => Real.exp (-(q * (θ ω : ℝ)))) :=
    Real.continuous_exp.measurable.comp ((measurable_const.mul hθ).neg)
  obtain ⟨K,hK⟩ := (isCompact_Icc.image hg.continuous.norm : IsCompact ((fun z : ℝ => ‖g z‖) '' Icc 0 R)).bddAbove
  have hWR : ∀ ω, W ω ≤ R := by
    intro ω
    dsimp [W]
    split
    · rename_i he
      exact (avram_locmoll_band_eligible_prepost X x C D hD δ R hxR θ hprefix ω (θ ω) le_rfl he).2.2
    · exact avram_locmoll_band_prepayment_upper X x C D hD δ R hxR θ hprefix ω (θ ω) le_rfl
  change Integrable (fun ω => Real.exp (-(q * (θ ω : ℝ))) * g (W ω)) P
  apply Integrable.of_bound (hE.mul (hg.continuous.measurable.comp hW)).aestronglyMeasurable (max K 0)
  apply Filter.Eventually.of_forall
  intro ω
  change ‖Real.exp (-(q * (θ ω : ℝ))) * g (W ω)‖ ≤ max K 0
  rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
  have hExp : Real.exp (-(q * (θ ω : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le (θ ω).2))
  have hb : ‖g (W ω)‖ ≤ max K 0 := by
    by_cases hn : W ω ≤ 0
    · rw [hZero _ hn,norm_zero]
      exact le_max_right _ _
    · exact (hK ⟨W ω,⟨le_of_not_ge hn,hWR ω⟩,rfl⟩).trans (le_max_left _ _)
  exact (mul_le_mul hExp hb (norm_nonneg _) (by norm_num)).trans (by simp)
