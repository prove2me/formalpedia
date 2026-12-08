-- Prove2me | solution 1 for Noba2018.Periodic.reflectLevyDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:44:26.294428+00:00
-- url     : https://prove2.me/submissions/a7fe02fe-6e59-412c-93a7-000a41f28d68

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Transfer a real jump integral and its integrability from the original
spectrally negative Lévy measure to the positive reflected density. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (π : ℝ → ℝ) (hπ : KLP2012.LevyDensity L π) (f : ℝ → ℝ) :
    (IntegrableOn f (Iio 0) L.ν ↔ IntegrableOn (fun j => f (-j)*π j) (Ioi 0)) ∧
    (∫ y in Iio (0 : ℝ), f y ∂L.ν) = ∫ j in Ioi (0 : ℝ), f (-j)*π j := by
  let ν₀ := (volume : Measure ℝ).restrict (Iio (0 : ℝ))
  let D (y : ℝ) := if y < 0 then ENNReal.ofReal (π (-y)) else 0
  have hD : Measurable D := by
    have he : D = ENNReal.ofReal ∘ fun y => if y < 0 then π (-y) else 0 := by
      funext y
      by_cases hy : y < 0 <;> simp [D,hy]
    rw [he]
    exact ENNReal.measurable_ofReal.comp hπ.1
  have hDfin : ∀ᵐ y ∂ν₀, D y < ⊤ := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Iio (a := (0:ℝ)))] with y hy
    have hy' : y < 0 := hy
    simp [D,hy']
  have heq : L.ν.restrict (Iio 0) = ν₀.withDensity D := by
    rw [hπ.2.2,restrict_withDensity measurableSet_Iio]
  have hδ : ∀ᵐ y ∂ν₀, (D y).toReal = π (-y) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Iio (a := (0:ℝ)))] with y hy
    have hy' : y < 0 := hy
    simp [D,hy', ENNReal.toReal_ofReal (hπ.2.1 _ (neg_pos.mpr hy'))]
  have hmir : IntegrableOn (fun y => f y*π (-y)) (Iio 0) ↔
      IntegrableOn (fun y => f (-y)*π y) (Ioi 0) := by
    have H := MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun y => f y*π (-y)) (s := Iio 0)
    have hb : (fun x : ℝ => -x) ⁻¹' Iio (0:ℝ) = Ioi 0 := by ext x; simp
    have H' : IntegrableOn (fun y => f (-y)*π (-(-y))) (Ioi 0) ↔
        IntegrableOn (fun y => f y*π (-y)) (Iio 0) := by simpa only [hb, Function.comp_def] using H
    simpa only [neg_neg] using H'.symm
  refine ⟨?_,?_⟩
  · change Integrable f (L.ν.restrict (Iio 0)) ↔ _
    rw [heq, integrable_withDensity_iff hD hDfin]
    exact (integrable_congr (hδ.mono fun y hy => by rw [hy])).trans hmir
  · change (∫ y, f y ∂L.ν.restrict (Iio 0)) = _
    rw [heq, integral_withDensity_eq_integral_toReal_smul hD hDfin]
    calc
      _ = ∫ y in Iio (0 : ℝ), f y*π (-y) := by
        apply integral_congr_ae
        filter_upwards [hδ] with y hy
        rw [smul_eq_mul,hy,mul_comm]
      _ = _ := by
        have hI := integral_comp_neg_Ioi 0 (fun y : ℝ => f y*π (-y))
        simpa only [neg_zero,neg_neg,integral_Iic_eq_integral_Iio] using hI.symm

