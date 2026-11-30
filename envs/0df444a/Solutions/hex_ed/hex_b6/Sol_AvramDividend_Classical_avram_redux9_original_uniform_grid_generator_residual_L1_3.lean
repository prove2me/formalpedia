-- Prove2me | solution 3 for AvramDividend.Classical.avram_redux9_original_uniform_grid_generator_residual_L1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-16T07:28:31.665654+00:00
-- url     : https://prove2.me/submissions/4f2df7f2-caa2-4d47-b4fb-3e1d39049d90
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_fc.hex_bb.Thm_AvramDividend_Classical_avram_bvb46_original_all_BV_residual_grid_B_equals_true_generator_G_ae
import Theorems.hex_93.hex_95.Thm_AvramDividend_Classical_avram_redux10_original_uniform_grid_generator_term_L1
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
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
    (u : ℕ → ℕ → ℝ≥0)
    (hgrid : ∀ n, u n 0 = 0 ∧
      ((u n (n + 1) : ℝ) = T - T / ((n : ℝ) + 2)))
    (hmono : ∀ n i, i < n + 1 → u n i ≤ u n (i + 1))
    (huniform : ∀ n i, (u n i : ℝ) = T * (i : ℝ) / ((n : ℝ) + 2)) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    ∃ B : ℕ → Ω → ℝ,
      (∀ n ω,
        let Z : ℕ → ℝ := fun i => Function.leftLim
          (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
        B n ω =
          (∑ i ∈ Finset.range (n + 1),
            if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
                0 < Z i ∧ ENNReal.ofReal (Z i) < C then
              Real.exp (-(q * (u n i : ℝ))) *
                (X.generator w (Z i) - q * w (Z i)) *
                ((u n (i + 1) : ℝ) - (u n i : ℝ))
            else 0) +
          (let J : ℝ≥0 → ℝ := fun t =>
            ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
              Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω
            else 0
           let R : ℝ≥0 → ℝ := fun t =>
            ((t : ℝ) * X.drift - X.X t ω) - J t
           ∑ i ∈ Finset.range (n + 1),
             (if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
                 0 < Z i ∧ ENNReal.ofReal (Z i) < C then
               Real.exp (-(q * (u n i : ℝ))) * deriv w (Z i)
             else 0) * (R (u n i) - R (u n (i + 1))))) ∧
      (∀ n, Integrable (B n) P) := by
  classical
  dsimp
  let Z : ℕ → ℕ → Ω → ℝ := fun n i ω =>
    Function.leftLim (fun t : ℝ≥0 =>
      x + X.X t ω - rightLimit D t ω) (u n i)
  let clock : ℕ → ℕ → Ω → Prop := fun n i ω =>
    (u n i : ℝ≥0∞) < ruinTime X x D ω
  let R : ℝ≥0 → Ω → ℝ := fun t ω =>
    ((t : ℝ) * X.drift - X.X t ω) -
      (∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
        Function.leftLim (fun s : ℝ≥0 => X.X s ω) v - X.X v ω
       else 0)
  let coeff : ℕ → ℕ → Ω → ℝ := fun n i ω =>
    if clock n i ω ∧ 0 < Z n i ω ∧ ENNReal.ofReal (Z n i ω) < C then
      Real.exp (-(q * (u n i : ℝ))) * deriv w (Z n i ω)
    else 0
  let G : ℕ → Ω → ℝ := fun n ω =>
    ∑ i ∈ Finset.range (n + 1),
      if clock n i ω ∧ 0 < Z n i ω ∧ ENNReal.ofReal (Z n i ω) < C then
        Real.exp (-(q * (u n i : ℝ))) *
          (X.generator w (Z n i ω) - q * w (Z n i ω)) *
          ((u n (i + 1) : ℝ) - (u n i : ℝ))
      else 0
  let B : ℕ → Ω → ℝ := fun n ω => G n ω +
    (∑ i ∈ Finset.range (n + 1),
      coeff n i ω * (R (u n i) ω - R (u n (i + 1)) ω))
  have hEq : ∀ᵐ ω ∂P, ∀ n, B n ω = G n ω :=
    avram_bvb46_original_all_BV_residual_grid_B_equals_true_generator_G_ae
      X hX hBV u R (by intro t ω; rfl)
      coeff B G (by intro n ω; rfl)
  have hG : ∀ n, Integrable (G n) P := by
    intro n
    exact avram_redux10_original_uniform_grid_generator_term_L1
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump
      T hT u hgrid hmono huniform n
  refine ⟨B, ?_, ?_⟩
  · intro n ω
    rfl
  · intro n
    have hBeq : (fun ω => B n ω) =ᵐ[P] (G n) := by
      filter_upwards [hEq] with ω hω
      exact hω n
    exact (hG n).congr hBeq.symm
