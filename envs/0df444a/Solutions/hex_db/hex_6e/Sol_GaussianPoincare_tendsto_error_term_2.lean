-- Prove2me | solution 1 for GaussianPoincare.tendsto_error_term_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:13:24.291949+00:00
-- url     : https://prove2.me/submissions/47157318-9192-4edb-bc0b-e0a50dc6d669

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_f0.hex_2d.Thm_GaussianPoincare_tendsto_sqrt_atTop

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution (K C : ℝ) :
    Tendsto (fun n : ℕ => 4 * K / Real.sqrt (n + 1 : ℝ) * C) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (Real.sqrt (n + 1 : ℝ))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
      tendsto_sqrt_atTop.comp h1
    exact tendsto_inv_atTop_zero.comp h2
  have h' : Tendsto (fun n : ℕ => 4 * K * C * (Real.sqrt (n + 1 : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using h.const_mul (4 * K * C)
  simp_rw [div_eq_mul_inv] at h' ⊢
  convert h' using 2 with n
  ring
end GaussianPoincare
