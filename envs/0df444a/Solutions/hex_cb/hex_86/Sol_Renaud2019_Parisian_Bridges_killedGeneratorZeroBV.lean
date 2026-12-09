-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.killedGeneratorZeroBV
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:58:44.091399+00:00
-- url     : https://prove2.me/submissions/f1ef5a77-da95-417b-ba5c-9792bb7597ae

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Theorems.hex_e6.hex_51.Thm_AvramDividend_Classical_generator_exp_eq_psi
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Theorems.hex_4f.hex_44.Thm_AvramDividend_Classical_levy_exponential_generatorIntegrable_of_moment
import Theorems.hex_f4.hex_64.Thm_AvramDividend_Classical_levy_generatorIntegrable_const_mul
import Theorems.hex_9f.hex_96.Thm_AvramDividend_Classical_levy_generator_const_mul

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (p q θ k d : ℝ)
    (hBV : L.BoundedVariation) (hθ : 0 ≤ θ) (hψ : L.ψ θ = p + q)
    (hneg : ∀ y ≤ 0, f y = k*Real.exp (θ*y))
    (hright : HasDerivWithinAt f d (Ici 0) 0) :
    killedGenerator L p q f 0 = p*k + L.drift*(d-θ*k) := by
  let j : ℝ → ℝ := fun y => k * Real.exp (θ * y)
  let m : ℝ → ℝ := (Ioo (-1 : ℝ) 0).indicator id
  let H : ℝ → ℝ := SpectrallyNegativeLevy.generatorIntegrand j 0
  have hjder : HasDerivAt j (θ*k) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul θ).exp).const_mul k)
    simpa [j, mul_comm k θ] using h
  have hd : boundaryDeriv f 0 = d := by
    rw [boundaryDeriv, if_pos rfl, hright.derivWithin (uniqueDiffWithinAt_Ici _)]
  have hf0 : f 0 = j 0 := hneg 0 le_rfl
  have hMI : IntegrableOn m (Iio (0 : ℝ)) L.ν := by
    apply Integrable.integrableOn
    change Integrable ((Ioo (-1 : ℝ) 0).indicator (id : ℝ → ℝ)) L.ν
    rw [integrable_indicator_iff measurableSet_Ioo]
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa [Real.norm_eq_abs] using hBV.2
  have hHI : IntegrableOn H (Iio (0 : ℝ)) L.ν :=
    levy_generatorIntegrable_const_mul L (fun y => Real.exp (θ*y)) k 0
      (levy_exponential_generatorIntegrable_of_moment L θ 0 hθ
        (levyWeight_integrable L).integrableOn)
  have he (y : ℝ) (hy : y < 0) : y * (Ioo (-1 : ℝ) 1).indicator 1 y = m y := by
    by_cases h : -1 < y
    · simp [m, mem_Ioo, h, hy, hy.trans zero_lt_one]
    · simp [m, mem_Ioo, h]
  have hed :
      (∫ y in Iio (0 : ℝ), jumpResidual f 0 y ∂L.ν) =
      (∫ y in Iio (0 : ℝ), H y ∂L.ν) + (θ*k-d)*
          (∫ y in Ioo (-1 : ℝ) 0, y ∂L.ν) := by
    have hpoint :
        jumpResidual f 0 =ᵐ[L.ν.restrict (Iio (0 : ℝ))] fun y => H y + (θ*k-d)*m y := by
      filter_upwards [ae_restrict_mem (μ := L.ν) measurableSet_Iio] with y hy
      have hy' := mem_Iio.mp hy
      simp only [jumpResidual, if_true, H, SpectrallyNegativeLevy.generatorIntegrand,
        zero_add, hd, hjder.deriv, hf0, show f y = j y from hneg y hy'.le, ← he y hy']
      ring
    rw [integral_congr_ae hpoint, integral_add hHI (hMI.const_mul _), integral_const_mul]
    rw [show (∫ y in Iio (0 : ℝ), m y ∂L.ν) =
        ∫ y in Ioo (-1 : ℝ) 0, y ∂L.ν by
      change (∫ y in Iio (0 : ℝ), (Ioo (-1 : ℝ) 0).indicator id y ∂L.ν) = _
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr Ioo_subset_Iio_self]
      rfl]
  have hG : L.generator j 0 =
      L.c*(θ*k) + (∫ y in Iio (0 : ℝ), H y ∂L.ν) := by
    rw [SpectrallyNegativeLevy.generator,hBV.1,hjder.deriv]
    ring
  have hGG : L.generator j 0 = k*(p+q) := by
    change L.generator (fun y => k * Real.exp (θ*y)) 0 = _
    rw [levy_generator_const_mul, generator_exp_eq_psi, hψ]
    simp
  rw [killedGenerator, if_pos rfl, if_neg (lt_irrefl (0 : ℝ)), add_zero,
      hd, hBV.1,hed, hneg 0 le_rfl,SpectrallyNegativeLevy.drift]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div,zero_mul,add_zero,mul_zero,Real.exp_zero,mul_one]
  rw [hG] at hGG
  linear_combination hGG
