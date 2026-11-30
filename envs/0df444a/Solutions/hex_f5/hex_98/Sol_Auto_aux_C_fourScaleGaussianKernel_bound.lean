-- Prove2me | solution 1 for Auto.aux_C_fourScaleGaussianKernel_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:49:04.416144+00:00
-- url     : https://prove2.me/submissions/5ae683a2-2ec8-4b69-a481-a11447a44441

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_16.hex_65.Thm_Auto_constantGaussianBumpEstimate
public import Theorems.hex_6f.hex_08.Thm_Auto_constantSecondGaussianEstimate

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    C_fourScaleGaussianKernel N ≤ (2 : ℝ) ^ (25 * (N + 1) ^ 3) := by
  have hG0 : C_gaussianBumpEstimate 0 ≤ (2 : ℝ) ^ 8 := by
    simpa using (constantGaussianBumpEstimate 0).1
  have hS0 : C_secondGaussianEstimate 0 ≤ (2 : ℝ) ^ 20 := by
    simpa using (constantSecondGaussianEstimate 0).1
  have hGexp0 : 8 ≤ 8 * (N + 1) ^ 2 := by
    nlinarith [Nat.zero_le N]
  have hSexp0 : 20 ≤ 20 * (N + 1) ^ 3 := by
    nlinarith [Nat.zero_le N]
  have hGmax : max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate N) ≤
      (2 : ℝ) ^ (8 * (N + 1) ^ 2) := by
    apply max_le
    · exact hG0.trans (pow_le_pow_right₀ (by norm_num) hGexp0)
    · exact (constantGaussianBumpEstimate N).1
  have hSmax : max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate N) ≤
      (2 : ℝ) ^ (20 * (N + 1) ^ 3) := by
    apply max_le
    · exact hS0.trans (pow_le_pow_right₀ (by norm_num) hSexp0)
    · exact (constantSecondGaussianEstimate N).1
  have hfirst : 2 * (2 : ℝ) ^ N *
      max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate N) ≤
      (2 : ℝ) ^ (1 + N + 8 * (N + 1) ^ 2) := by
    have hfac : 0 ≤ 2 * (2 : ℝ) ^ N := by positivity
    calc
      2 * (2 : ℝ) ^ N * max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate N) ≤
          2 * (2 : ℝ) ^ N * (2 : ℝ) ^ (8 * (N + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hGmax hfac
      _ = (2 : ℝ) ^ (1 + N + 8 * (N + 1) ^ 2) := by
        rw [pow_add, pow_add]
        norm_num
  have hsecond : (2 : ℝ) ^ N * max (C_secondGaussianEstimate 0)
      (C_secondGaussianEstimate N) ≤ (2 : ℝ) ^ (N + 20 * (N + 1) ^ 3) := by
    calc
      (2 : ℝ) ^ N * max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate N) ≤
          (2 : ℝ) ^ N * (2 : ℝ) ^ (20 * (N + 1) ^ 3) :=
        mul_le_mul_of_nonneg_left hSmax (by positivity)
      _ = (2 : ℝ) ^ (N + 20 * (N + 1) ^ 3) := by rw [pow_add]
  have hfirstExp : (1 + N + 8 * (N + 1) ^ 2) + 1 ≤ 25 * (N + 1) ^ 3 := by
    nlinarith [Nat.zero_le N]
  have hsecondExp : (N + 20 * (N + 1) ^ 3) + 1 ≤ 25 * (N + 1) ^ 3 := by
    nlinarith [Nat.zero_le N]
  have hmaxExp : max (1 + N + 8 * (N + 1) ^ 2) (N + 20 * (N + 1) ^ 3) + 1 ≤
      25 * (N + 1) ^ 3 := by
    apply Nat.succ_le_iff.mpr
    apply max_lt
    · exact Nat.lt_of_succ_le hfirstExp
    · exact Nat.lt_of_succ_le hsecondExp
  rw [C_fourScaleGaussianKernel, C_smoothDecay2]
  calc
    2 * (2 : ℝ) ^ N * max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate N) +
        (2 : ℝ) ^ N * max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate N) ≤
        (2 : ℝ) ^ (1 + N + 8 * (N + 1) ^ 2) +
          (2 : ℝ) ^ (N + 20 * (N + 1) ^ 3) := add_le_add hfirst hsecond
    _ ≤ (2 : ℝ) ^ max (1 + N + 8 * (N + 1) ^ 2) (N + 20 * (N + 1) ^ 3) +
          (2 : ℝ) ^ max (1 + N + 8 * (N + 1) ^ 2) (N + 20 * (N + 1) ^ 3) := by
      apply add_le_add
      · exact pow_le_pow_right₀ (by norm_num) (Nat.le_max_left _ _)
      · exact pow_le_pow_right₀ (by norm_num) (Nat.le_max_right _ _)
    _ = (2 : ℝ) ^ (max (1 + N + 8 * (N + 1) ^ 2) (N + 20 * (N + 1) ^ 3) + 1) := by
      rw [pow_succ]
      ring
    _ ≤ (2 : ℝ) ^ (25 * (N + 1) ^ 3) :=
      pow_le_pow_right₀ (by norm_num) hmaxExp
end Auto
