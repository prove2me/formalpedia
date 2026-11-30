-- Prove2me | solution 1 for Auto.aux_constantDiagonalSquareRoot_gaussianBumpDecay_zero_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:01:06.682838+00:00
-- url     : https://prove2.me/submissions/c8d80036-5710-49fa-b8e8-18c9d4e11783

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_19.hex_20.Thm_Auto_aux_constantDiagonalSquareRoot_four_mul_one_add_le_four_pow_succ
public import Theorems.hex_c7.hex_11.Thm_Auto_aux_constantDiagonalSquareRoot_rpow_four_pow_succ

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
    C_gaussianBumpDecay 0 N ≤ (2 : ℝ) ^ ((N + 1) ^ 2) := by
  rw [C_gaussianBumpDecay]
  norm_num [Real.rpow_zero, Real.rpow_one]
  have hbase := aux_constantDiagonalSquareRoot_four_mul_one_add_le_four_pow_succ N
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ 4 * ((N + 1 : ℕ) : ℝ)) hbase
    (by positivity : 0 ≤ (N : ℝ) / 2)
  have hnat : N * (N + 1) ≤ (N + 1) ^ 2 := by
    nlinarith [Nat.zero_le N]
  calc
    (4 * ((N : ℝ) + 1)) ^ ((N : ℝ) / 2) ≤
        ((4 : ℝ) ^ (N + 1)) ^ ((N : ℝ) / 2) := by
      simpa [Nat.cast_add, Nat.cast_one] using hpow
    _ = (2 : ℝ) ^ (N * (N + 1)) :=
      aux_constantDiagonalSquareRoot_rpow_four_pow_succ N
    _ ≤ (2 : ℝ) ^ ((N + 1) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) hnat
end Auto
