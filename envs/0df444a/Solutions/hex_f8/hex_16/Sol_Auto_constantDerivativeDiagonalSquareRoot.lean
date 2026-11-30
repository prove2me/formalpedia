-- Prove2me | solution 1 for Auto.constantDerivativeDiagonalSquareRoot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:07.159129+00:00
-- url     : https://prove2.me/submissions/29b4f187-67bf-4e39-a6a3-47ab741a7c46

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_22.hex_40.Thm_Auto_aux_twoBumpEstimate_two_two
public import Theorems.hex_0d.hex_c5.Thm_Auto_aux_constantDerivativeDiagonalSquareRoot_gaussianBumpDecay_one_bound
public import Theorems.hex_5a.hex_58.Thm_Auto_aux_constantDerivativeDiagonalSquareRoot_two
public import Theorems.hex_f1.hex_23.Thm_Auto_aux_constantDerivativeDiagonalSquareRoot_two_lt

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
      C_derivativeDiagonalSquareRoot N ≤
        (2 : ℝ) ^ (1 + max ((N + 1) ^ 2 + 4) 15)) ∧
    C_derivativeDiagonalSquareRoot 2 = 9 * 2 ^ 10 * Real.sqrt 19 ∧
    C_derivativeDiagonalSquareRoot 2 < 2 ^ 16 := by
  constructor
  · intro N _hN
    rw [C_derivativeDiagonalSquareRoot]
    have hone := aux_constantDerivativeDiagonalSquareRoot_gaussianBumpDecay_one_bound N
    have hsecond :
        C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * C_twoBumpEstimate 2 2 ≤
          (2 : ℝ) ^ 15 := by
      rw [aux_twoBumpEstimate_two_two]
      norm_num [C_gaussianBumpDecay, Real.rpow_natCast, Real.sqrt_eq_rpow]
      have hroot : (76 : ℝ) ^ (1 / 2 : ℝ) ≤ 9 := by
        rw [← Real.sqrt_eq_rpow]
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 76),
          Real.sqrt_nonneg (76 : ℝ)]
      nlinarith
    have hmax : max (C_gaussianBumpDecay 1 N)
        (C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * C_twoBumpEstimate 2 2) ≤
          (2 : ℝ) ^ max ((N + 1) ^ 2 + 4) 15 := by
      apply max_le
      · exact hone.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_max_left _ _))
      · exact hsecond.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_max_right _ _))
    calc
      2 * max (C_gaussianBumpDecay 1 N)
          (C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * C_twoBumpEstimate 2 2) ≤
          2 * (2 : ℝ) ^ max ((N + 1) ^ 2 + 4) 15 :=
        mul_le_mul_of_nonneg_left hmax (by norm_num)
      _ = (2 : ℝ) ^ (1 + max ((N + 1) ^ 2 + 4) 15) := by
        rw [pow_succ]
        ring
  exact ⟨aux_constantDerivativeDiagonalSquareRoot_two,
    aux_constantDerivativeDiagonalSquareRoot_two_lt⟩
end Auto
