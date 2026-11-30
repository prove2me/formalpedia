-- Prove2me | solution 1 for AvramDividend.Classical.avram_gbB265_original_zerojump_unscaled_increment_gaussian_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-13T22:51:33.609835+00:00
-- url     : https://prove2.me/submissions/8623d69b-b4d5-484a-aae8-a5cfbed0cad5

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_8b.hex_2d.Thm_AvramDividend_Classical_avram_p4_a_gaussian_original_normalised_increment_mgf_matches_gaussian
import Theorems.hex_35.hex_26.Thm_AvramDividend_Classical_avram_p4_a_gaussian_original_normalised_increment_exponential_integrable
import Theorems.hex_4f.hex_b1.Thm_AvramDividend_Classical_measure_eq_of_pos_mgf_on_ray

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

/-- Positive-ray moment generating functions identify a Gaussian pushforward law. -/
private theorem gaussianLaw_of_positiveMGF
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (m : ℝ) (v : ℝ≥0)
    (hInt : ∀ θ : ℝ, 0 < θ →
      Integrable (fun ω => Real.exp (θ * Z ω)) P)
    (hMGF : ∀ θ : ℝ, 0 < θ →
      mgf Z P θ = mgf id (gaussianReal m v) θ) :
    Measure.map Z P = gaussianReal m v := by
  letI : IsProbabilityMeasure (Measure.map Z P) :=
    Measure.isProbabilityMeasure_map hZ.aemeasurable
  apply measure_eq_of_pos_mgf_on_ray
  · intro θ hθ
    have hA : AEStronglyMeasurable (fun y : ℝ => Real.exp (θ * y))
        (Measure.map Z P) := by fun_prop
    exact (integrable_map_measure hA hZ.aemeasurable).mpr
      (hInt θ hθ)
  · intro θ hθ
    exact integrable_exp_mul_gaussianReal θ
  · intro θ hθ
    have hA : AEStronglyMeasurable (fun y : ℝ => Real.exp (θ * y))
        (Measure.map Z P) := by fun_prop
    have hI := hMGF θ hθ
    simp only [mgf, id] at hI
    rw [integral_map hZ.aemeasurable hA]
    exact hI


/-- Original zero-jump Levy centred normalized increments have exact Gaussian law. -/
private theorem normalizedLaw_local
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hν : X.ν = 0) (hσ : 0 < X.σ)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Measure.map (fun ω =>
      ((X.X t ω - X.X s ω) - ((t - s : ℝ≥0) : ℝ) * X.c) / X.σ) P =
      gaussianReal 0 (t - s) := by
  letI : IsProbabilityMeasure P := X.isProbability
  have ht : Measurable (X.X t) := (X.adapted t).mono (𝓕.le t) le_rfl
  have hs : Measurable (X.X s) := (X.adapted s).mono (𝓕.le s) le_rfl
  let Z : Ω → ℝ := fun ω =>
    ((X.X t ω - X.X s ω) - ((t - s : ℝ≥0) : ℝ) * X.c) / X.σ
  have hZ : Measurable Z := by
    dsimp [Z]
    fun_prop
  change Measure.map Z P = gaussianReal 0 (t - s)
  apply gaussianLaw_of_positiveMGF P Z hZ 0 (t - s)
  · intro θ hθ
    simpa [Z] using
      avram_p4_a_gaussian_original_normalised_increment_exponential_integrable
        X X hν rfl hσ s t hst θ hθ.le
  · intro θ hθ
    simpa [Z] using
      avram_p4_a_gaussian_original_normalised_increment_mgf_matches_gaussian
        X X hν rfl hσ s t hst θ hθ.le


/-- Exact original future Levy increment law, with its original drift and volatility. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hν : X.ν = 0) (hσ : 0 < X.σ)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Measure.map (fun ω => X.X t ω - X.X s ω) P =
      gaussianReal (((t - s : ℝ≥0) : ℝ) * X.c)
        ((NNReal.mk (X.σ ^ 2) (sq_nonneg X.σ)) * ((t - s : ℝ≥0) : NNReal)) := by
  let Z : Ω → ℝ := fun ω =>
    ((X.X t ω - X.X s ω) - ((t - s : ℝ≥0) : ℝ) * X.c) / X.σ
  have hMt : Measurable (X.X t) := (X.adapted t).mono (𝓕.le t) le_rfl
  have hMs : Measurable (X.X s) := (X.adapted s).mono (𝓕.le s) le_rfl
  have hZ : Measurable Z := by dsimp [Z]; fun_prop
  have hLaw : HasLaw Z (gaussianReal 0 (t - s)) P := by
    constructor
    · exact hZ.aemeasurable
    · exact normalizedLaw_local X hν hσ s t hst
  have hAffine := gaussianReal_add_const
    (gaussianReal_mul_const hLaw X.σ)
    (((t - s : ℝ≥0) : ℝ) * X.c)
  have hEq : (fun ω => Z ω * X.σ + ((t - s : ℝ≥0) : ℝ) * X.c) =
      (fun ω => X.X t ω - X.X s ω) := by
    funext ω
    dsimp [Z]
    have hne : X.σ ≠ 0 := ne_of_gt hσ
    field_simp
    ring
  rw [hEq] at hAffine
  simpa only [mul_zero, zero_add] using hAffine.map_eq
