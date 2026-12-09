-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.killedGeneratorZeroMatchingSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:58:44.153906+00:00
-- url     : https://prove2.me/submissions/5149ed5d-f8e6-4ecf-a80c-175434ed406d

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring
import Theorems.hex_e6.hex_51.Thm_AvramDividend_Classical_generator_exp_eq_psi
import Theorems.hex_9f.hex_96.Thm_AvramDividend_Classical_levy_generator_const_mul

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (p q θ k : ℝ)
    (hψ : L.ψ θ = p + q)
    (hneg : ∀ y ≤ 0, f y = k*Real.exp (θ*y))
    (hright : HasDerivWithinAt f (θ*k) (Ici 0) 0) :
    killedGenerator L p q f 0 = p*k + L.σ^2/2*(boundarySecond f 0 - θ^2*k) := by
  let j : ℝ → ℝ := fun y => k * Real.exp (θ * y)
  have hjder : HasDerivAt j (θ*k) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul θ).exp).const_mul k)
    simpa [j, mul_comm k θ] using h
  have hd : boundaryDeriv f 0 = deriv j 0 := by
    rw [boundaryDeriv, if_pos rfl, hright.derivWithin (uniqueDiffWithinAt_Ici _), hjder.deriv]
  have hf0 : f 0 = j 0 := hneg 0 le_rfl
  have hjump :
      (∫ y in Iio (0 : ℝ), jumpResidual f 0 y ∂L.ν) =
      ∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand j 0 y ∂L.ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := L.ν) measurableSet_Iio] with y hy
    simp only [jumpResidual, if_true, SpectrallyNegativeLevy.generatorIntegrand,
      zero_add, hd, hf0, show f y = j y from hneg y (le_of_lt (mem_Iio.mp hy))]
  have hjder₂ : iteratedDeriv 2 j 0 = θ^2*k := by
    have H (y : ℝ) : HasDerivAt j (θ*j y) y := by
      simpa only [one_mul, mul_one, id_eq, j, mul_left_comm, mul_comm (Real.exp _) θ, mul_assoc] using
        ((((hasDerivAt_id y).const_mul θ).exp).const_mul k)
    have H' : HasDerivAt (deriv j) (θ*(θ*j 0)) 0 := by
      rw [deriv_eq H]
      exact (H 0).const_mul θ
    rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, H'.deriv]
    simp [j,pow_two,mul_assoc]
  have hfG : L.c*boundaryDeriv f 0+L.σ^2/2*boundarySecond f 0+
      (∫ y in Iio (0 : ℝ), jumpResidual f 0 y ∂L.ν) =
      L.generator j 0 + L.σ^2/2*(boundarySecond f 0-θ^2*k) := by
    rw [hd,hjump,SpectrallyNegativeLevy.generator,hjder₂]
    ring
  rw [killedGenerator, if_pos rfl, if_neg (lt_irrefl (0 : ℝ)), add_zero, hfG, hf0]
  change L.generator (fun y => k*Real.exp (θ*y)) 0 + _ - q*(k*Real.exp (θ*0)) = _
  rw [levy_generator_const_mul, generator_exp_eq_psi, hψ]
  simp only [mul_zero,Real.exp_zero,one_mul,mul_one]
  ring
