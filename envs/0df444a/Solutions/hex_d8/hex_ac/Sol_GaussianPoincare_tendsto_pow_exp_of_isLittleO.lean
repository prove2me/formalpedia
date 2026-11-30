-- Prove2me | solution 1 for GaussianPoincare.tendsto_pow_exp_of_isLittleO
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:23:01.392114+00:00
-- url     : https://prove2.me/submissions/5d6ea20a-569a-4cd8-b98f-b74aff06c18a

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution {f : ℕ → ℂ} (t : ℂ)
    (hf : (fun n ↦ f n - (1 + t / n)) =o[atTop] fun n ↦ 1 / (n : ℝ)) :
    Tendsto (fun n ↦ f n ^ n) atTop (𝓝 (exp t)) := by
  let g n := f n - 1
  have fg n : f n = 1 + g n := by ring
  simp_rw [fg, add_sub_add_left_eq_sub] at hf ⊢
  apply Complex.tendsto_one_add_pow_exp_of_tendsto
  rw [← tendsto_sub_nhds_zero_iff]
  apply hf.tendsto_inv_smul_nhds_zero.congr'
  filter_upwards [eventually_ne_atTop 0] with n h0
  have hn0R : (n : ℝ) ≠ 0 := by
    exact_mod_cast h0
  have hn0C : (n : ℂ) ≠ 0 := by
    exact_mod_cast h0
  have hcoef : (((1 / (n : ℝ))⁻¹ : ℝ) : ℂ) = (n : ℂ) := by
    field_simp [hn0R]
    norm_num
  calc
    (1 / (n : ℝ))⁻¹ • (g n - t / (n : ℂ))
        = (((1 / (n : ℝ))⁻¹ : ℝ) : ℂ) * (g n - t / (n : ℂ)) := by
          exact RCLike.real_smul_eq_coe_mul ((1 / (n : ℝ))⁻¹) (g n - t / (n : ℂ))
    _ = (n : ℂ) * (g n - t / (n : ℂ)) := by rw [hcoef]
    _ = (n : ℂ) * g n - t := by rw [mul_sub, mul_div_cancel₀ t hn0C]
end GaussianPoincare
