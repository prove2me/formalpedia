-- Prove2me | solution 1 for SYK.abs_beta_expectation_normHam_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:10.141841+00:00
-- url     : https://prove2.me/submissions/9650a701-494e-43eb-8fd4-73372f2f4874

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
public import Definitions.hex_d5.hex_5d.Def_SYK_SuperConcentration_MajoranaBound
public import Definitions.hex_76.hex_ec.Def_SYK_SuperConcentration_Main
public import Theorems.hex_5c.hex_85.Thm_SYK_abs_beta_expectation_normHam_sq_le_exact
public import Theorems.hex_4b.hex_5d.Thm_SYK_couplingScale_nonneg

section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open MeasureTheory
open ProbabilityTheory
namespace SYK
open GaussianConcentration
private theorem exactLipschitzSq_nonneg (P : Params) (β : NNReal) :
    0 ≤ exactLipschitzSq P β := by
  exact mul_nonneg (sq_nonneg _)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
private theorem couplingScale_mul_sqrt_choose_le
    (P : Params) :
    couplingScale P *
        Real.sqrt ((Nat.choose P.N (P.q - 1) : ℝ) / (P.q : ℝ)) ≤
      1 / Real.sqrt (P.q : ℝ) := by
  unfold couplingScale
  ring_nf
  norm_num
  suffices hfactorial :
      Real.sqrt ((P.q - 1).factorial * P.N.choose (P.q - 1)) ≤
        Real.sqrt (P.N ^ (P.q - 1)) by
    field_simp at *
    rw [div_le_div_iff₀]
    · rw [Real.sqrt_mul (by positivity)] at hfactorial
      nlinarith [show 0 ≤ Real.sqrt P.q by positivity]
    · exact mul_pos
        (Real.sqrt_pos.mpr
          (pow_pos (Nat.cast_pos.mpr (by linarith [P.q_pos, P.q_le_N])) _))
        (Real.sqrt_pos.mpr
          (Nat.cast_pos.mpr (by linarith [P.q_pos, P.q_le_N])))
    · exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr P.q_pos)
  refine Real.sqrt_le_sqrt ?_
  rw_mod_cast [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow _ _
private theorem abs_beta_expectation_normHam_le_exact
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : IsDensityMatrix ρ)
    (V : CouplingSpace P.N P.q) :
    |(β : ℝ) * (expectation ρ (normalizedHamiltonian P M V)).re|
      ≤ Real.sqrt (exactLipschitzSq P β) * ‖V‖ := by
  have hsq := abs_beta_expectation_normHam_sq_le_exact P β M ρ hρ V
  calc
    |(β : ℝ) * (expectation ρ (normalizedHamiltonian P M V)).re| =
        Real.sqrt
          (|(β : ℝ) * (expectation ρ (normalizedHamiltonian P M V)).re| ^ 2) := by
            rw [Real.sqrt_sq (abs_nonneg _)]
    _ ≤ Real.sqrt (exactLipschitzSq P β * ‖V‖ ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (exactLipschitzSq P β) * ‖V‖ := by
      rw [Real.sqrt_mul (exactLipschitzSq_nonneg P β), Real.sqrt_sq_eq_abs,
        abs_of_nonneg (norm_nonneg V)]
private theorem sqrt_exactLipschitzSq
    (P : Params) (β : NNReal) :
    Real.sqrt (exactLipschitzSq P β) =
      |(β : ℝ)| * couplingScale P *
        Real.sqrt ((Nat.choose P.N (P.q - 1) : ℝ) / (P.q : ℝ)) := by
  rw [exactLipschitzSq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    abs_mul]
  have hscale : 0 ≤ couplingScale P := by
    exact couplingScale_nonneg P
  rw [abs_of_nonneg hscale]
end SYK
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open MeasureTheory
open ProbabilityTheory
open SYK
open GaussianConcentration
namespace SYK
theorem _root_.solution
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : IsDensityMatrix ρ)
    (V : CouplingSpace P.N P.q) :
    |(β : ℝ) * (expectation ρ (normalizedHamiltonian P M V)).re|
      ≤ (|(β : ℝ)| / Real.sqrt (P.q : ℝ)) * ‖V‖ := by
  refine le_trans (abs_beta_expectation_normHam_le_exact P β M ρ hρ V) ?_
  rw [sqrt_exactLipschitzSq P β]
  have hscale := mul_le_mul_of_nonneg_left
    (couplingScale_mul_sqrt_choose_le P) (abs_nonneg (β : ℝ))
  have := mul_le_mul_of_nonneg_right hscale (norm_nonneg V)
  convert this using 1 <;> ring
end SYK
