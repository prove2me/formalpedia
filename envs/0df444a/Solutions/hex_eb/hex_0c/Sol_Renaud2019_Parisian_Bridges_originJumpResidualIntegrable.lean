-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.originJumpResidualIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:59:14.151125+00:00
-- url     : https://prove2.me/submissions/42ab4129-6410-4ade-b6cf-51dd0404a8a3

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
    (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (θ k d : ℝ)
    (hθ : 0 ≤ θ) (hfit : L.BoundedVariation ∨ d = θ*k)
    (hneg : ∀ y ≤ 0, f y = k*Real.exp (θ*y))
    (hright : HasDerivWithinAt f d (Ici 0) 0) :
    IntegrableOn (jumpResidual f 0) (Iio 0) L.ν := by
  let j : ℝ → ℝ := fun y => k * Real.exp (θ * y)
  let m : ℝ → ℝ := (Ioo (-1 : ℝ) 0).indicator id
  let H : ℝ → ℝ := SpectrallyNegativeLevy.generatorIntegrand j 0
  have hjder : HasDerivAt j (θ*k) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul θ).exp).const_mul k)
    simpa [j, mul_comm k θ] using h
  have hd : boundaryDeriv f 0 = d := by
    rw [boundaryDeriv, if_pos rfl, hright.derivWithin (uniqueDiffWithinAt_Ici _)]
  have hf0 : f 0 = j 0 := hneg 0 le_rfl
  have hHI : IntegrableOn H (Iio (0 : ℝ)) L.ν :=
    levy_generatorIntegrable_const_mul L (fun y => Real.exp (θ*y)) k 0
      (levy_exponential_generatorIntegrable_of_moment L θ 0 hθ
        (levyWeight_integrable L).integrableOn)
  have he (y : ℝ) (hy : y < 0) : y * (Ioo (-1 : ℝ) 1).indicator 1 y = m y := by
    by_cases h : -1 < y
    · simp [m, mem_Ioo, h, hy, hy.trans zero_lt_one]
    · simp [m, mem_Ioo, h]
  have hpoint :
      jumpResidual f 0 =ᵐ[L.ν.restrict (Iio (0 : ℝ))] fun y => H y + (θ*k-d)*m y := by
    filter_upwards [ae_restrict_mem (μ := L.ν) measurableSet_Iio] with y hy
    have hy' := mem_Iio.mp hy
    simp only [jumpResidual, if_true, H, SpectrallyNegativeLevy.generatorIntegrand,
      zero_add, hd, hjder.deriv, hf0, show f y = j y from hneg y hy'.le, ← he y hy']
    ring
  apply Integrable.congr _ hpoint.symm
  rcases hfit with hBV | hmatch
  · have hMI : IntegrableOn m (Iio (0 : ℝ)) L.ν := by
      apply Integrable.integrableOn
      change Integrable ((Ioo (-1 : ℝ) 0).indicator (id : ℝ → ℝ)) L.ν
      rw [integrable_indicator_iff measurableSet_Ioo]
      refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      simpa [Real.norm_eq_abs] using hBV.2
    exact hHI.add (hMI.const_mul _)
  · simp only [hmatch,sub_self,zero_mul,add_zero]
    exact hHI
