-- Prove2me | solution 1 for LiCriterion.xiPairedFactor_phi_norm_sub_one_le_of_one_le_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:30:55.105169+00:00
-- url     : https://prove2.me/submissions/afd66359-b34e-419b-8a4a-eda8c62b251e

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution {r : ℝ} (hr_lt_one : r < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) {ρ : NontrivialZero} (hρ : (1 : ℝ) ≤ ‖ρ.val‖) :
    ‖xiPairedFactor ρ (1 / (1 - z)) - 1‖
      ≤ (4 * ((1 / (1 - r) + (1 / 2 : ℝ)) ^ 2)) * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
  -- This lemma is only used for M-test style bounds, so we keep the estimate deliberately crude.
  have hz_norm : ‖z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hz_ne_one : z ≠ 1 := by
    intro hz1
    have hz_lt_one : (‖z‖ : ℝ) < 1 := lt_of_lt_of_le hz_norm hr_lt_one.le
    exact (ne_of_lt hz_lt_one) (by simp [hz1])
  have h_sub_ne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz_ne_one.symm
  -- Bound `‖1/(1-z)‖` by `1/(1-r)` on the ball.
  have h_inv_bound : ‖(1 : ℂ) / ((1 : ℂ) - z)‖ ≤ (1 : ℝ) / (1 - r) := by
    have h1 : (1 - r) ≤ ‖(1 : ℂ) - z‖ := by
      have htmp : (1 : ℝ) - ‖z‖ ≤ ‖(1 : ℂ) - z‖ := by
        simpa using (norm_sub_norm_le (1 : ℂ) z)
      have hle : (1 : ℝ) - r ≤ (1 : ℝ) - ‖z‖ := by linarith [hz_norm.le]
      exact le_trans hle htmp
    have hpos : 0 < (1 : ℝ) - r := by linarith [hr_lt_one]
    have hrecip : (1 : ℝ) / ‖(1 : ℂ) - z‖ ≤ (1 : ℝ) / ((1 : ℝ) - r) :=
      one_div_le_one_div_of_le hpos h1
    simpa [div_eq_mul_inv] using hrecip
  -- Bound `‖1/(1-z) - 1 / 2‖` by `1/(1-r) + 1 / 2`.
  have hA : ‖(1 : ℂ) / ((1 : ℂ) - z) - (1 / 2 : ℂ)‖ ≤ (1 : ℝ) / (1 - r) + (1 / 2 : ℝ) := by
    have htri :
        ‖(1 : ℂ) / ((1 : ℂ) - z) - (1 / 2 : ℂ)‖ ≤
          ‖(1 : ℂ) / ((1 : ℂ) - z)‖ + ‖(1 / 2 : ℂ)‖ := by
      simpa [sub_eq_add_neg] using
        (norm_add_le ((1 : ℂ) / ((1 : ℂ) - z)) (-(1 / 2 : ℂ)))
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    nlinarith [htri, h_inv_bound, hhalf]
  -- Compare `‖ρ - 1 / 2‖` to `‖ρ‖`.
  have hρhalf : (ρ.val : ℂ) - (1 / 2 : ℂ) ≠ 0 := by
    have hρne : (ρ.val : ℂ) ≠ (1 / 2 : ℂ) := by
      intro hEq
      have hnorm : (‖ρ.val‖ : ℝ) = (1 / 2 : ℝ) := by
        simp [hEq]
      have : (1 : ℝ) ≤ (1 / 2 : ℝ) := by simpa [hnorm] using hρ
      nlinarith
    exact sub_ne_zero.mpr hρne
  have hden_ge0 : (‖ρ.val‖ : ℝ) - (1 / 2 : ℝ) ≤ ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ := by
    simpa using (norm_sub_norm_le (ρ.val : ℂ) (1 / 2 : ℂ))
  have hden_ge : (‖ρ.val‖ : ℝ) / 2 ≤ ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ := by
    have : (‖ρ.val‖ : ℝ) / 2 ≤ (‖ρ.val‖ : ℝ) - (1 / 2 : ℝ) := by linarith [hρ]
    exact le_trans this hden_ge0
  have hden_pos : 0 < ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ := norm_pos_iff.2 hρhalf
  -- Rewrite and bound norms, using `‖-(a/b)^2‖ = ‖a‖^2 / ‖b‖^2`.
  have hnorm :
      ‖xiPairedFactor ρ (1 / (1 - z)) - 1‖
        =
        ‖(1 / (1 - z) : ℂ) - (1 / 2 : ℂ)‖ ^ 2 / ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2 := by
    calc
      ‖xiPairedFactor ρ (1 / (1 - z)) - 1‖
          =
          ‖-((((1 / (1 - z) : ℂ) - (1 / 2 : ℂ)) / ((ρ.val : ℂ) - (1 / 2 : ℂ))) ^ 2)‖ := by
            simp [xiPairedFactor]
      _ = ‖(((1 / (1 - z) : ℂ) - (1 / 2 : ℂ)) / ((ρ.val : ℂ) - (1 / 2 : ℂ))) ^ 2‖ := by
            simp
      _ = ‖(((1 / (1 - z) : ℂ) - (1 / 2 : ℂ)) / ((ρ.val : ℂ) - (1 / 2 : ℂ)))‖ ^ 2 := by
            exact norm_pow
              (((1 / (1 - z) : ℂ) - (1 / 2 : ℂ)) / ((ρ.val : ℂ) - (1 / 2 : ℂ))) 2
      _ = (‖(1 / (1 - z) : ℂ) - (1 / 2 : ℂ)‖ / ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖) ^ 2 := by
            simp
      _ = ‖(1 / (1 - z) : ℂ) - (1 / 2 : ℂ)‖ ^ 2 / ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2 := by
            simp [div_pow]
  -- Use the bound on the numerator and the `‖ρ-1 / 2‖ ≥ ‖ρ‖/2` denominator estimate.
  rw [hnorm]
  have hnum_sq :
      ‖(1 / (1 - z) : ℂ) - (1 / 2 : ℂ)‖ ^ 2 ≤ ((1 : ℝ) / (1 - r) + (1 / 2 : ℝ)) ^ 2 :=
    by
      -- square `hA`
      have hA_nonneg : 0 ≤ ‖(1 / (1 - z) : ℂ) - (1 / 2 : ℂ)‖ := by positivity
      have hB_nonneg : 0 ≤ (1 : ℝ) / (1 - r) + (1 / 2 : ℝ) := by
        have hpos : 0 < (1 : ℝ) - r := by linarith [hr_lt_one]
        have hnonneg1 : 0 ≤ (1 : ℝ) / (1 - r) := by
          exact (div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hpos.le)
        have hnonneg2 : 0 ≤ (1 / 2 : ℝ) := by norm_num
        linarith
      -- `mul_le_mul` gives `a*a ≤ b*b`
      simpa [pow_two] using mul_le_mul hA hA hA_nonneg hB_nonneg
  have hden_sq :
      ((‖ρ.val‖ : ℝ) / 2) ^ 2 ≤ ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2 := by
    -- square `hden_ge`
    have hC_nonneg : 0 ≤ (‖ρ.val‖ : ℝ) / 2 := by positivity
    have hD_nonneg : 0 ≤ ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ := by positivity
    simpa [pow_two] using mul_le_mul hden_ge hden_ge hC_nonneg hD_nonneg
  have hpos_den : 0 < ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2 := by positivity
  have hpos_rho : 0 < (‖ρ.val‖ : ℝ) := norm_pos_iff.2 (NontrivialZero.ne_zero ρ)
  have hpos_rho_sq : 0 < (‖ρ.val‖ : ℝ) ^ 2 := by positivity
  have hinv_den :
      (1 : ℝ) / ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2 ≤ (4 : ℝ) * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
    -- invert the squared inequality
    have hrecip :
        (1 : ℝ) / ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2 ≤ (1 : ℝ) / (((‖ρ.val‖ : ℝ) / 2) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hden_sq
    -- simplify
    have hsimp :
        (1 : ℝ) / (((‖ρ.val‖ : ℝ) / 2) ^ 2) = (4 : ℝ) * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
      field_simp [hpos_rho_sq.ne']
      norm_num
    simpa [hsimp] using hrecip
  -- combine: (num^2 / den^2) ≤ (A^2) * (4/‖ρ‖^2)
  have hmain :
      ‖(1 / (1 - z) : ℂ) - (1 / 2 : ℂ)‖ ^ 2 / ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2
        ≤ ((1 : ℝ) / (1 - r) + (1 / 2 : ℝ)) ^ 2 * ((4 : ℝ) * ((1 : ℝ) / ‖ρ.val‖ ^ 2)) := by
    have hnonneg : 0 ≤ ((1 : ℝ) / (1 - r) + (1 / 2 : ℝ)) ^ 2 := by positivity
    have : ‖(1 / (1 - z) : ℂ) - (1 / 2 : ℂ)‖ ^ 2 / ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2
        = ‖(1 / (1 - z) : ℂ) - (1 / 2 : ℂ)‖ ^ 2 * ((1 : ℝ) / ‖(ρ.val : ℂ) - (1 / 2 : ℂ)‖ ^ 2) := by
      simp [div_eq_mul_inv]
    rw [this]
    refine mul_le_mul hnum_sq hinv_den (by positivity) (by positivity)
  -- Rearrange constants to match the statement.
  have hrearr :
      ((1 : ℝ) / (1 - r) + (1 / 2 : ℝ)) ^ 2 * ((4 : ℝ) * ((1 : ℝ) / ‖ρ.val‖ ^ 2))
        = (4 : ℝ) * ((1 : ℝ) / (1 - r) + (1 / 2 : ℝ)) ^ 2 * ((1 : ℝ) / ‖ρ.val‖ ^ 2) := by
    ring
  simpa [hrearr, mul_assoc, mul_left_comm, mul_comm] using hmain
end LiCriterion
