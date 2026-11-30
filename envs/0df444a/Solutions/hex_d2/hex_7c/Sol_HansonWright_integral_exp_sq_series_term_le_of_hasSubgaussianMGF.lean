-- Prove2me | solution 1 for HansonWright.integral_exp_sq_series_term_le_of_hasSubgaussianMGF
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:02:03.79876+00:00
-- url     : https://prove2.me/submissions/73b1d3d9-e57d-40a0-85a9-bdd850c71998

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_2d.hex_4c.Thm_HansonWright_integral_even_power_le_of_hasSubgaussianMGF
import Theorems.hex_53.hex_ce.Thm_HansonWright_factorial_two_mul_div_factorial_le_succ_pow
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {θ : ℝ} (hθ : 0 ≤ θ) (m : ℕ) :
    ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ
      ≤ exp 1 * (θ * ((c : ℝ) + 1) * exp 1) ^ m := by
  let q : ℝ := ((2 * m + 1 : ℕ) : ℝ) / ((c : ℝ) + 1)
  let s : ℝ := sqrt q
  have hc1_pos : 0 < (c : ℝ) + 1 := by positivity
  have hq_pos : 0 < q := by
    dsimp [q]
    positivity
  have hq_nonneg : 0 ≤ q := hq_pos.le
  have hs_pos : 0 < s := by
    dsimp [s]
    exact sqrt_pos.mpr hq_pos
  have hs_pow : s ^ (2 * m) = q ^ m := by
    dsimp [s]
    rw [pow_mul, sq_sqrt hq_nonneg]
  have hs_sq : s ^ 2 = q := by
    dsimp [s]
    rw [sq_sqrt hq_nonneg]
  have hmoment := integral_even_power_le_of_hasSubgaussianMGF h hs_pos m
  have hterm_eq :
      ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ =
        (θ ^ m / (Nat.factorial m : ℝ)) * ∫ ω, X ω ^ (2 * m) ∂μ := by
    calc ∫ ω, θ ^ m * X ω ^ (2 * m) / (Nat.factorial m : ℝ) ∂μ
        = ∫ ω, (θ ^ m / (Nat.factorial m : ℝ)) * X ω ^ (2 * m) ∂μ := by
          apply integral_congr_ae
          filter_upwards with ω
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
      _ = (θ ^ m / (Nat.factorial m : ℝ)) * ∫ ω, X ω ^ (2 * m) ∂μ := by
          rw [integral_const_mul]
  rw [hterm_eq]
  have hcoef_nonneg : 0 ≤ θ ^ m / (Nat.factorial m : ℝ) := by
    positivity
  calc (θ ^ m / (Nat.factorial m : ℝ)) * ∫ ω, X ω ^ (2 * m) ∂μ
      ≤ (θ ^ m / (Nat.factorial m : ℝ)) *
          ((Nat.factorial (2 * m) : ℝ) / s ^ (2 * m) *
            exp ((c : ℝ) * s ^ 2 / 2)) := by
        exact mul_le_mul_of_nonneg_left hmoment hcoef_nonneg
    _ = θ ^ m *
          (((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) / q ^ m) *
            exp ((c : ℝ) * q / 2) := by
        rw [hs_pow, hs_sq]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
    _ ≤ θ ^ m * (((c : ℝ) + 1) ^ m) * exp (m + 1 : ℝ) := by
        have hfac := factorial_two_mul_div_factorial_le_succ_pow m
        have hratio :
            ((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) / q ^ m
              ≤ ((c : ℝ) + 1) ^ m := by
          have hnum_pos : 0 < (((2 * m + 1 : ℕ) : ℝ) ^ m) := by positivity
          have hc1pow_nonneg : 0 ≤ ((c : ℝ) + 1) ^ m := by positivity
          calc
            ((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) / q ^ m
                = ((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) *
                  (((c : ℝ) + 1) ^ m / (((2 * m + 1 : ℕ) : ℝ) ^ m)) := by
                    dsimp [q]
                    rw [div_pow]
                    field_simp [hc1_pos.ne']
            _ ≤ (((2 * m + 1 : ℕ) : ℝ) ^ m) *
                  (((c : ℝ) + 1) ^ m / (((2 * m + 1 : ℕ) : ℝ) ^ m)) := by
                    exact mul_le_mul_of_nonneg_right hfac
                      (div_nonneg hc1pow_nonneg hnum_pos.le)
            _ = ((c : ℝ) + 1) ^ m := by
                    field_simp [ne_of_gt hnum_pos]
        have hexp_le : exp ((c : ℝ) * q / 2) ≤ exp (m + 1 : ℝ) := by
          apply exp_le_exp.mpr
          have hc_le : (c : ℝ) / ((c : ℝ) + 1) ≤ 1 := by
            rw [div_le_one hc1_pos]
            linarith
          have hnon : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) / 2 := by positivity
          calc
            (c : ℝ) * q / 2 =
                ((c : ℝ) / ((c : ℝ) + 1)) * (((2 * m + 1 : ℕ) : ℝ) / 2) := by
                  dsimp [q]
                  field_simp [hc1_pos.ne']
            _ ≤ 1 * (((2 * m + 1 : ℕ) : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right hc_le hnon
            _ ≤ (m + 1 : ℝ) := by
                norm_num
                nlinarith
        calc
          θ ^ m * (((Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ)) / q ^ m) *
              exp ((c : ℝ) * q / 2)
              ≤ θ ^ m * ((c : ℝ) + 1) ^ m * exp ((c : ℝ) * q / 2) := by
                gcongr
          _ ≤ θ ^ m * ((c : ℝ) + 1) ^ m * exp (m + 1 : ℝ) := by
                gcongr
    _ = exp 1 * (θ * ((c : ℝ) + 1) * exp 1) ^ m := by
        rw [show (m + 1 : ℝ) = (m : ℝ) + 1 by norm_num, exp_add]
        rw [show exp (m : ℝ) = exp 1 ^ m by
          rw [show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]]
        rw [mul_pow, mul_pow]
        ring
end HansonWright
