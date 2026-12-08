-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.scalePrimitiveWeightedJumpProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:41:26.846312+00:00
-- url     : https://prove2.me/submissions/f5e44de6-108f-4970-9d97-0e68b7ea7583

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e2.hex_49.Thm_Noba2018_Periodic_Bridges_integrableProductOfSignedSections
import Theorems.hex_f3.hex_51.Thm_Noba2018_Periodic_Bridges_causalGeneratorLaplaceFibre
import Theorems.hex_d6.hex_de.Thm_Noba2018_Periodic_Bridges_scalePrimitiveJumpSign
import Theorems.hex_78.hex_50.Thm_AvramDividend_Classical_exp_compensated_jump_integrable_levy
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (θ : ℝ) (hθ : 0 ≤ θ)
    (A : ℝ → ℝ) (hAm : Monotone A) (hAn : ∀ x, 0 ≤ A x)
    (hU0 : ∀ x < 0, Wbar A x = 0) (hUnn : ∀ x, 0 ≤ Wbar A x)
    (hD : ∀ x > 0, deriv (Wbar A) x = A x) :
    let U := Wbar A
    let E (x : ℝ) := Real.exp (-(θ*x))
    let J := SpectrallyNegativeLevy.generatorIntegrand U
    let K (p : ℝ × ℝ) := E p.1*J p.1 p.2
    let Z := ∫ x in Ioi (0 : ℝ), E x*U x
    let B (y : ℝ) := Real.exp (θ*y)-1-θ*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => 1) y
    IntegrableOn (fun x => E x*U x) (Ioi 0) →
    IntegrableOn (fun x => E x*deriv U x) (Ioi 0) →
    (∫ x in Ioi (0 : ℝ), E x*deriv U x) = θ*Z →
    Integrable K ((volume.restrict (Ioi 0)).prod (L.ν.restrict (Iio 0))) ∧
    (∀ᵐ y ∂L.ν.restrict (Iio 0), (∫ x in Ioi (0 : ℝ), K (x,y)) = Z*B y) := by
  dsimp only
  let U := Wbar A
  let E (x : ℝ) := Real.exp (-(θ*x))
  let J := SpectrallyNegativeLevy.generatorIntegrand U
  let K (p : ℝ × ℝ) := E p.1*J p.1 p.2
  let Z := ∫ x in Ioi (0 : ℝ), E x*U x
  let B (y : ℝ) := Real.exp (θ*y)-1-θ*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => 1) y
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let ν : Measure ℝ := L.ν.restrict (Iio 0)
  letI : SigmaFinite L.ν := avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields L
  intro hi hDi he
  obtain ⟨hUm,hSign⟩ := Noba2018.Periodic.Bridges.scalePrimitiveJumpSign A hAm hAn hD
  have H (y : ℝ) (hy : y ≤ 0) :
      Integrable (fun x => K (x,y)) μ ∧ (∫ x, K (x,y) ∂μ) = Z*B y :=
    Noba2018.Periodic.Bridges.causalGeneratorLaplaceFibre U hU0 hUnn hUm θ hi hDi he y hy
  have hνn : ∀ᵐ z ∂ν, z < 0 := ae_restrict_mem measurableSet_Iio
  have hμp : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hFI : ∀ᵐ y ∂ν, Integrable (fun x => K (x,y)) μ :=
    hνn.mono fun y hy => (H y hy.le).1
  have hFE : ∀ᵐ y ∂ν, (∫ x, K (x,y) ∂μ) = Z*B y :=
    hνn.mono fun y hy => (H y hy.le).2
  have hKsign : ∀ᵐ y ∂ν, (∀ᵐ x ∂μ, 0 ≤ K (x,y)) ∨ (∀ᵐ x ∂μ, K (x,y) ≤ 0) := by
    filter_upwards [hνn] with y hy
    by_cases h : -1 < y
    · exact Or.inl (hμp.mono fun x hx => mul_nonneg (Real.exp_nonneg _) (by
        simpa [J,h] using hSign x hx y hy))
    · exact Or.inr (hμp.mono fun x hx => mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by
        simpa [J,h] using hSign x hx y hy))
  have hKo : Integrable (fun y => ∫ x, K (x,y) ∂μ) ν := by
    refine ((exp_compensated_jump_integrable_levy L θ hθ).const_mul Z).congr ?_
    filter_upwards [hFE] with y hy
    exact hy.symm
  have hMe : Measurable K := by
    have hUme : Measurable U := hUm.measurable
    have hDme : Measurable (deriv U) := measurable_deriv _
    have hI : Measurable ((Ioo (-1 : ℝ) 1).indicator fun _ => (1:ℝ)) :=
      measurable_const.indicator measurableSet_Ioo
    dsimp [K,E,J,SpectrallyNegativeLevy.generatorIntegrand]
    fun_prop
  exact ⟨Noba2018.Periodic.Bridges.integrableProductOfSignedSections μ ν K
      hMe.aestronglyMeasurable hFI hKsign hKo,hFE⟩
