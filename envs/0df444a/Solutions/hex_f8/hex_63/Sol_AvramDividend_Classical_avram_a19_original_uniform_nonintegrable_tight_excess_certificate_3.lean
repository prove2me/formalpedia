-- Prove2me | solution 3 for AvramDividend.Classical.avram_a19_original_uniform_nonintegrable_tight_excess_certificate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-15T00:41:41.200488+00:00
-- url     : https://prove2.me/submissions/3d65ac97-2cca-48c6-a5ba-6ff7dc5e427f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_07.hex_d7.Thm_AvramDividend_Classical_avram_a19_nonint_original_compensated_error_without_meas
import Theorems.hex_b6.hex_45.Thm_AvramDividend_Classical_avram_a19_nonint_original_tight_excess_measurable
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0) (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω → 0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω))) (T : ℝ) (hT : 0 < T)
    (u : ℕ → ℕ → ℝ≥0) (hgrid : ∀ n, u n 0 = 0 ∧
      ((u n (n + 1) : ℝ) = T - T / ((n : ℝ) + 2))) (hmono : ∀ n i, i < n + 1 → u n i ≤ u n (i + 1))
    (huniform : ∀ n i, (u n i : ℝ) = T * (i : ℝ) / ((n : ℝ) + 2)) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
        (if (S : ℝ≥0∞) < ruinTime X x D ω then Real.exp (-(q * T)) * w (riskProcess X x D S ω)
        else 0)
    ∃ M B : ℕ → Ω → ℝ, (∀ n ω,
        let Z : ℕ → ℝ := fun i => Function.leftLim
          (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
        B n ω =
          (∑ i ∈ Finset.range (n + 1),
            if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧ 0 < Z i ∧ ENNReal.ofReal (Z i) < C then
              Real.exp (-(q * (u n i : ℝ))) * (X.generator w (Z i) - q * w (Z i)) *
                ((u n (i + 1) : ℝ) - (u n i : ℝ)) else 0) +
          (let J : ℝ≥0 → ℝ := fun t =>
            ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
              Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω
            else 0
           let R : ℝ≥0 → ℝ := fun t =>
             ((t : ℝ) * X.drift - X.X t ω) - J t
           ∑ i ∈ Finset.range (n + 1), (if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
                 0 < Z i ∧ ENNReal.ofReal (Z i) < C then
               Real.exp (-(q * (u n i : ℝ))) * deriv w (Z i)
             else 0) * (R (u n i) - R (u n (i + 1))))) ∧ (∀ n, Integrable (M n) P ∧
        (∫ ω, M n ω ∂P) = 0) ∧ (∀ n, Integrable
        (fun ω => max (F n ω - (w x + (M n ω + B n ω))) 0) P) ∧ Tendsto
        (fun n => ∫ ω, max (F n ω - (w x + (M n ω + B n ω))) 0 ∂P) atTop (nhds (0 : ℝ)) := by
  intro δ S F
  let B : ℕ → Ω → ℝ := fun n ω =>
    let Z : ℕ → ℝ := fun i => Function.leftLim
      (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
    (∑ i ∈ Finset.range (n + 1), if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
            0 < Z i ∧ ENNReal.ofReal (Z i) < C then Real.exp (-(q * (u n i : ℝ))) *
            (X.generator w (Z i) - q * w (Z i)) * ((u n (i + 1) : ℝ) - (u n i : ℝ))
        else 0) + (let J : ℝ≥0 → ℝ := fun t =>
        ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
          Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω
        else 0
       let R : ℝ≥0 → ℝ := fun t =>
         ((t : ℝ) * X.drift - X.X t ω) - J t
       ∑ i ∈ Finset.range (n + 1), (if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
             0 < Z i ∧ ENNReal.ofReal (Z i) < C then Real.exp (-(q * (u n i : ℝ))) * deriv w (Z i)
         else 0) * (R (u n i) - R (u n (i + 1))))
  obtain ⟨M, Err, hM, hErrI, hErrLim, hBudget⟩ :=
    avram_a19_nonint_original_compensated_error_without_meas
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump T hT u hgrid hmono huniform B (by intro n ω; rfl)
  let E : ℕ → Ω → ℝ := fun n ω => max (F n ω - (w x + (M n ω + B n ω))) 0
  have hMeas (n : ℕ) : AEStronglyMeasurable (E n) P := by
    exact avram_a19_nonint_original_tight_excess_measurable
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump T hT u hgrid hmono huniform
      B (by intro n ω; rfl) M (fun n => (hM n).1) n
  have hBound : ∀ n, ∀ᵐ ω ∂P, E n ω ≤ max (Err n ω) 0 := by
    intro n
    filter_upwards [hBudget n] with ω hb
    dsimp [E]; apply max_le
    · linarith
    · exact le_max_right _ _
  have hEI : ∀ n, Integrable (E n) P := by
    intro n
    refine (hErrI n).mono' (hMeas n) ?_
    filter_upwards [hBound n] with ω hb
    have he : 0 ≤ E n ω := by exact le_max_right _ _
    have hr : 0 ≤ max (Err n ω) 0 := by exact le_max_right _ _
    simpa only [Real.norm_eq_abs, abs_of_nonneg he, abs_of_nonneg hr] using hb
  refine ⟨M, B, (by intro n ω; rfl), hM, (by simpa only [E] using hEI), ?_⟩
  have hLo (n : ℕ) : 0 ≤ ∫ ω, E n ω ∂P := by
    apply integral_nonneg; intro ω
    exact le_max_right _ _
  have hHi (n : ℕ) : (∫ ω, E n ω ∂P) ≤ (∫ ω, max (Err n ω) 0 ∂P) :=
    integral_mono_ae (hEI n) (hErrI n) (hBound n)
  have hLim := squeeze_zero hLo hHi hErrLim
  simpa only [E] using hLim
