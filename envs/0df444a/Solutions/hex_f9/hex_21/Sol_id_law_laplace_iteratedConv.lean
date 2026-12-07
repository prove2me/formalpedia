-- Prove2me | solution 1 for id_law_laplace_iteratedConv
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T11:02:36.493599+00:00
-- url     : https://prove2.me/submissions/279e13f1-a96b-4a37-91e0-29374f89cb7f

import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENNReal.Real

open MeasureTheory MeasureTheory.Measure ENNReal
open scoped NNReal ENNReal

theorem solution (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] (n : ℕ) (θ : ℝ≥0) :
    ∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(ρ.iteratedConv n)
      = (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂ρ) ^ n := by
  have hf : Measurable
      (fun z : ℝ≥0 => ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ)))) := by
    measurability
  have hsplit : ∀ x y : ℝ≥0,
      ENNReal.ofReal (Real.exp (-(θ : ℝ) * ((x + y : ℝ≥0) : ℝ)))
        = ENNReal.ofReal (Real.exp (-(θ : ℝ) * (x : ℝ)))
          * ENNReal.ofReal (Real.exp (-(θ : ℝ) * (y : ℝ))) := by
    intro x y
    rw [NNReal.coe_add, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  induction n with
  | zero =>
    simp [iteratedConv_zero]
  | succ n ih =>
    have hinner : ∀ x : ℝ≥0,
        (∫⁻ y, ENNReal.ofReal (Real.exp (-(θ : ℝ) * ((x + y : ℝ≥0) : ℝ)))
            ∂(ρ.iteratedConv n))
          = ENNReal.ofReal (Real.exp (-(θ : ℝ) * (x : ℝ)))
            * (∫⁻ z, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (z : ℝ))) ∂ρ) ^ n := by
      intro x
      have h1 : (∫⁻ y, ENNReal.ofReal (Real.exp (-(θ : ℝ) * ((x + y : ℝ≥0) : ℝ)))
              ∂(ρ.iteratedConv n))
          = ∫⁻ y, ENNReal.ofReal (Real.exp (-(θ : ℝ) * (x : ℝ)))
              * ENNReal.ofReal (Real.exp (-(θ : ℝ) * (y : ℝ)))
              ∂(ρ.iteratedConv n) := by
        apply lintegral_congr
        intro y
        exact hsplit x y
      rw [h1, lintegral_const_mul _ hf, ih]
    rw [iteratedConv_succ, lintegral_conv hf, pow_succ]
    simp only [hinner]
    rw [lintegral_mul_const _ hf, mul_comm]
