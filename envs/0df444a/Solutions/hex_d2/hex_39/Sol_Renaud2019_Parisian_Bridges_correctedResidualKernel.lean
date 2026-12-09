-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.correctedResidualKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:52:04.630131+00:00
-- url     : https://prove2.me/submissions/6d3d2c12-9409-49d4-abd5-f36f334841b0

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (F w : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    (hR : ∀ u z, 0 ≤ F (u+z)-F u-deriv F u*z+z^2)
    (A : Set ℝ)
    (hI : ∀ u ∈ A, L.GeneratorIntegrable w u)
    (hw : ∀ u ∈ A, w u = F u)
    (hwd : ∀ u ∈ A, deriv w u = deriv F u)
    (hwz : ∀ u ∈ A, ∀ z ∈ Ioo (-1 : ℝ) 0, w (u+z) = F (u+z)) :
    let ν₀ := L.ν.restrict (Ioo (-1 : ℝ) 0)
    let J (u z : ℝ) := F (u+z)-F u-deriv F u*z+z^2
    let V (u : ℝ) := ∫ z, J u z ∂ν₀
    Measurable V ∧ (∀ u, 0 ≤ V u) ∧
    ∀ u ∈ A, Integrable (J u) ν₀ ∧ ENNReal.ofReal (V u) = ∫⁻ z, ENNReal.ofReal (J u z) ∂ν₀ := by
  dsimp only
  let S := Ioo (-1 : ℝ) 0
  let ν₀ := L.ν.restrict S
  let J (u z : ℝ) := F (u+z)-F u-deriv F u*z+z^2
  let V (u : ℝ) := ∫ z, J u z ∂ν₀
  letI : SigmaFinite L.ν := avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields L
  have hFm : Measurable F := hF.continuous.measurable
  have hFdm : Measurable (deriv F) := (hF.continuous_deriv (by norm_num)).measurable
  have hJ : Measurable (Function.uncurry J) :=
    (((hFm.comp (measurable_fst.add measurable_snd)).sub (hFm.comp measurable_fst)).sub
      ((hFdm.comp measurable_fst).mul measurable_snd)).add (measurable_snd.pow_const 2)
  refine ⟨hJ.stronglyMeasurable.integral_prod_right.measurable,
    fun u => integral_nonneg (hR u),?_⟩
  intro u hu
  have hS : MeasurableSet S := measurableSet_Ioo
  have hSub : S ⊆ Iio 0 := fun _ hz => hz.2
  have h2I : IntegrableOn (fun z : ℝ => z^2) S L.ν := by
    apply (levyWeight_integrable L).integrableOn.congr_fun _ hS
    intro z hz
    change min 1 (z^2) = z^2
    rw [min_eq_right]
    have hab : |z| ≤ |(1 : ℝ)| := by
      rw [abs_one]
      exact abs_le.mpr ⟨hz.1.le,hz.2.le.trans zero_le_one⟩
    simpa using sq_le_sq.mpr hab
  have ha := ((hI u hu).mono_set hSub).add h2I
  have hJV : Integrable (J u) ν₀ := by
    apply ha.congr_fun _ hS
    intro z hz
    have hz' : z ∈ Ioo (-1 : ℝ) 1 := ⟨hz.1,hz.2.trans zero_lt_one⟩
    simp only [J,SpectrallyNegativeLevy.generatorIntegrand,Pi.add_apply,indicator_of_mem hz',
      Pi.one_apply,mul_one,hw u hu,hwd u hu,hwz u hu z hz]
  exact ⟨hJV,ofReal_integral_eq_lintegral_ofReal hJV (ae_of_all _ (hR u))⟩
