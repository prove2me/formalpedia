-- Prove2me | solution 1 for Hadamard.hasFiniteOrder_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:11:04.069726+00:00
-- url     : https://prove2.me/submissions/f4007155-ba34-4abb-af5d-f7c8713defea

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (f g : ℂ → ℂ) (hf : hasFiniteOrder f) (hg : hasFiniteOrder g) :
    hasFiniteOrder (f * g) := by
  obtain ⟨hf_diff, ρf, Rf, hf_bound⟩ := hf
  obtain ⟨hg_diff, ρg, Rg, hg_bound⟩ := hg
  constructor
  · exact Differentiable.mul hf_diff hg_diff
  · -- Set ρ := max ρf ρg + 1, R := max(Rf, Rg, 1) + 1
    use max ρf ρg + 1, max (max Rf Rg) 1 + 1
    intro z hz
    simp only [Pi.mul_apply, norm_mul]
 -- Prove side conditions first
    -- We need Rf ≤ |z|, Rg ≤ |z|, 1 ≤ |z|, 2 ≤ |z|
    have hzf : Rf ≤ ‖z‖ := by
      have : Rf ≤ max (max Rf Rg) 1 + 1 := by
        have : Rf ≤ max Rf Rg := le_max_left Rf Rg
        have : max Rf Rg ≤ max (max Rf Rg) 1 := le_max_left _ _
        linarith
      linarith
    have hzg : Rg ≤ ‖z‖ := by
      have : Rg ≤ max (max Rf Rg) 1 + 1 := by
        have : Rg ≤ max Rf Rg := le_max_right Rf Rg
        have : max Rf Rg ≤ max (max Rf Rg) 1 := le_max_left _ _
        linarith
      linarith
    have hz_ge_1 : 1 ≤ ‖z‖ := by
      have : 1 ≤ max (max Rf Rg) 1 + 1 := by
        have : 1 ≤ max (max Rf Rg) 1 := le_max_right _ _
        linarith
      linarith
    have hz_ge_2 : 2 ≤ ‖z‖ := by
      have : 2 ≤ max (max Rf Rg) 1 + 1 := by
        have : (2 : ℝ) = 1 + 1 := by norm_num
        linarith [le_max_right (max Rf Rg) (1 : ℝ)]
      linarith
    have hz_pos : 0 < ‖z‖ := by linarith
    -- Now prove the main inequality using explicit transitivity
    -- Step 1: ‖f z‖ * ‖g z‖ < exp(‖z‖^ρf + ‖z‖^ρg)
    have step1 : ‖f z‖ * ‖g z‖ < Real.exp (‖z‖ ^ ρf + ‖z‖ ^ ρg) := by
      have h_mul : ‖f z‖ * ‖g z‖ < Real.exp (‖z‖ ^ ρf) * Real.exp (‖z‖ ^ ρg) :=
        mul_lt_mul'' (hf_bound z hzf) (hg_bound z hzg) (norm_nonneg _) (norm_nonneg _)
      rw [← Real.exp_add] at h_mul
      exact h_mul
    -- Step 2: ‖z‖^ρf + ‖z‖^ρg ≤ 2·‖z‖^max(ρf,ρg)
    have step2 : ‖z‖ ^ ρf + ‖z‖ ^ ρg ≤ 2 * ‖z‖ ^ max ρf ρg := by
      -- For 1 ≤ ‖z‖, rpow is monotone in the exponent
      have h1 : ‖z‖ ^ ρf ≤ ‖z‖ ^ max ρf ρg := by
        apply Real.rpow_le_rpow_of_exponent_le hz_ge_1
        exact le_max_left ρf ρg
      have h2 : ‖z‖ ^ ρg ≤ ‖z‖ ^ max ρf ρg := by
        apply Real.rpow_le_rpow_of_exponent_le hz_ge_1
        exact le_max_right ρf ρg
      linarith
    -- Step 3: 2·‖z‖^max ≤ ‖z‖·‖z‖^max = ‖z‖^(max+1)
    have step3 : 2 * ‖z‖ ^ max ρf ρg ≤ ‖z‖ ^ (max ρf ρg + 1) := by
      have h_mul : 2 * ‖z‖ ^ max ρf ρg ≤ ‖z‖ * ‖z‖ ^ max ρf ρg :=
        mul_le_mul_of_nonneg_right hz_ge_2 (Real.rpow_nonneg (norm_nonneg z) _)
      have h_rpow : ‖z‖ * ‖z‖ ^ max ρf ρg = ‖z‖ ^ (max ρf ρg + 1) := by
        -- Use nth_rewrite to target only the first ‖z‖, avoiding nested powers
        nth_rewrite 1 [← Real.rpow_one ‖z‖]
        rw [← Real.rpow_add hz_pos, add_comm]
      rw [← h_rpow]
      exact h_mul
    -- Combine: exp is monotone, so the chain of inequalities gives the result
    calc ‖f z‖ * ‖g z‖
        < Real.exp (‖z‖ ^ ρf + ‖z‖ ^ ρg) := step1
      _ ≤ Real.exp (2 * ‖z‖ ^ max ρf ρg) := Real.exp_le_exp.mpr step2
      _ ≤ Real.exp (‖z‖ ^ (max ρf ρg + 1)) := Real.exp_le_exp.mpr step3
end Hadamard
