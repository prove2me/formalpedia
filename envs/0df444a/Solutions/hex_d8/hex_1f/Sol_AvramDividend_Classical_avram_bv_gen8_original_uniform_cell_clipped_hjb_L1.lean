-- Prove2me | solution 1 for AvramDividend.Classical.avram_bv_gen8_original_uniform_cell_clipped_hjb_L1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-06T17:30:11.114868+00:00
-- url     : https://prove2.me/submissions/9d111695-3730-4680-94cb-a0497b2852d8

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_c8.hex_43.Thm_AvramDividend_Classical_avram_a19_generator_uniform_cell_aeStronglyMeasurable
open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
noncomputable section

/-- The original stopped generator HJB cell has L¹ bounded negative truncations. -/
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
    (u : ℕ → ℕ → ℝ≥0)
    (hgrid : ∀ n, u n 0 = 0 ∧
      ((u n (n + 1) : ℝ) = T - T / ((n : ℝ) + 2)))
    (hmono : ∀ n i, i < n + 1 → u n i ≤ u n (i + 1))
    (huniform : ∀ n i, (u n i : ℝ) = T * (i : ℝ) / ((n : ℝ) + 2))
    (K : ℝ) (hK : 0 ≤ K) :
    ∀ n i, i < n + 1 → Integrable (fun ω => max (-K) (
      let Z : ℕ → ℝ := fun j => Function.leftLim
        (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n j)
      if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
          0 < Z i ∧ ENNReal.ofReal (Z i) < C then
        Real.exp (-(q * (u n i : ℝ))) *
          (X.generator w (Z i) - q * w (Z i)) *
          ((u n (i + 1) : ℝ) - (u n i : ℝ))
      else 0)) P := by
  letI : IsProbabilityMeasure P := X.isProbability
  intro n i hi
  let F : Ω → ℝ := fun ω =>
    let Z : ℕ → ℝ := fun j => Function.leftLim
      (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n j)
    if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
        0 < Z i ∧ ENNReal.ofReal (Z i) < C then
      Real.exp (-(q * (u n i : ℝ))) *
        (X.generator w (Z i) - q * w (Z i)) *
        ((u n (i + 1) : ℝ) - (u n i : ℝ))
    else 0
  change Integrable (fun ω => max (-K) (F ω)) P
  have hMeas : AEStronglyMeasurable F P :=
    avram_a19_generator_uniform_cell_aeStronglyMeasurable
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      T hT u hgrid hmono huniform n i hi
  have hstep : 0 ≤ (u n (i + 1) : ℝ) - (u n i : ℝ) := by
    exact sub_nonneg.mpr (by exact_mod_cast hmono n i hi)
  have hNonpos : ∀ ω, F ω ≤ 0 := by
    intro ω
    dsimp [F]
    split_ifs with hactive
    · have hG : X.generator w (Function.leftLim
          (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)) -
          q * w (Function.leftLim
          (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)) ≤ 0 :=
        (hw_gen _ hactive.2.1 hactive.2.2).2
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hG) hstep
    · exact le_refl _
  have hcont : Continuous (fun z : ℝ => max (-K) z) :=
    continuous_const.max continuous_id
  have hClip : AEStronglyMeasurable (fun ω => max (-K) (F ω)) P :=
    hcont.comp_aestronglyMeasurable hMeas
  have hBound : ∀ ω, ‖max (-K) (F ω)‖ ≤ K := by
    intro ω
    have hLower : -K ≤ max (-K) (F ω) := le_max_left _ _
    have hUpper : max (-K) (F ω) ≤ 0 :=
      max_le (neg_nonpos.mpr hK) (hNonpos ω)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hLower, le_trans hUpper hK⟩
  exact Integrable.of_bound hClip K (Filter.Eventually.of_forall hBound)
