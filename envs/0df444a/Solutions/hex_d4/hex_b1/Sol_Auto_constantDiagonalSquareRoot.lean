-- Prove2me | solution 1 for Auto.constantDiagonalSquareRoot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:01.699952+00:00
-- url     : https://prove2.me/submissions/444e593c-bfee-4bda-a24b-35369211c74c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_22.hex_40.Thm_Auto_aux_twoBumpEstimate_two_two
public import Theorems.hex_f6.hex_28.Thm_Auto_aux_constantDiagonalSquareRoot_gaussianBumpDecay_zero_bound
public import Theorems.hex_ca.hex_9e.Thm_Auto_aux_constantDiagonalSquareRoot_two
public import Theorems.hex_74.hex_e1.Thm_Auto_aux_constantDiagonalSquareRoot_two_lt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    (∀ N : ℕ, 1 ≤ N →
      C_diagonalSquareRoot N ≤ (2 : ℝ) ^ (1 + max ((N + 1) ^ 2) 12)) ∧
    C_diagonalSquareRoot 2 = 51 * 2 ^ 6 * Real.sqrt 2 ∧
    C_diagonalSquareRoot 2 < 2 ^ 13 := by
  constructor
  · intro N _hN
    rw [C_diagonalSquareRoot]
    have hzero := aux_constantDiagonalSquareRoot_gaussianBumpDecay_zero_bound N
    have hsecond :
        C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay * C_twoBumpEstimate 2 2 ≤
          (2 : ℝ) ^ 12 := by
      rw [C_squareRootGaussianDecay, aux_twoBumpEstimate_two_two]
      norm_num [C_gaussianBumpDecay, Real.rpow_natCast, Real.sqrt_eq_rpow]
    have hmax : max (C_gaussianBumpDecay 0 N)
        (C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay * C_twoBumpEstimate 2 2) ≤
          (2 : ℝ) ^ max ((N + 1) ^ 2) 12 := by
      apply max_le
      · exact hzero.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_max_left _ _))
      · exact hsecond.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_max_right _ _))
    have hsqrt : Real.sqrt (2 : ℝ) ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_nonneg (2 : ℝ)]
    have hfirstnonneg : 0 ≤ C_gaussianBumpDecay 0 N := by
      unfold C_gaussianBumpDecay
      apply mul_nonneg
      · exact Real.rpow_nonneg (by positivity) _
      · exact Real.rpow_nonneg (by positivity) _
    calc
      Real.sqrt 2 * max (C_gaussianBumpDecay 0 N)
          (C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay * C_twoBumpEstimate 2 2) ≤
          2 * (2 : ℝ) ^ max ((N + 1) ^ 2) 12 := by
        apply mul_le_mul hsqrt hmax
        · exact hfirstnonneg.trans (le_max_left _ _)
        · norm_num
      _ = (2 : ℝ) ^ (1 + max ((N + 1) ^ 2) 12) := by
        rw [pow_succ]
        ring
  exact ⟨aux_constantDiagonalSquareRoot_two,
    aux_constantDiagonalSquareRoot_two_lt⟩
end Auto
