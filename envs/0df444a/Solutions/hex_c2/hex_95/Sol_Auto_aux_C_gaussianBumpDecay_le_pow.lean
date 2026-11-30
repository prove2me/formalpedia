-- Prove2me | solution 1 for Auto.aux_C_gaussianBumpDecay_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:41:54.209073+00:00
-- url     : https://prove2.me/submissions/627a71ab-b26d-4f44-8c02-7a9be02571b5

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_9e.hex_7e.Thm_Auto_aux_nat_le_two_pow

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N m : ℕ) (hm : m ≤ N) :
    C_gaussianBumpDecay m (N + 2) ≤ (2 : ℝ) ^ (2 * N ^ 2 + 14 * N + 10) := by
  have hmOne : m + 1 ≤ N + 1 := Nat.succ_le_succ hm
  have hbase1 : 38 * ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (N + 7) := by
    calc
      38 * ((m + 1 : ℕ) : ℝ) ≤ 64 * ((N + 1 : ℕ) : ℝ) := by
        apply mul_le_mul (by norm_num : (38 : ℝ) ≤ 64)
        · exact_mod_cast hmOne
        · positivity
        · norm_num
      _ ≤ 64 * (2 : ℝ) ^ (N + 1) := by
        gcongr
        exact_mod_cast aux_nat_le_two_pow (N + 1)
      _ = (2 : ℝ) ^ (N + 7) := by
        rw [show (64 : ℝ) = 2 ^ 6 by norm_num]
        rw [← pow_add]
        congr 1
        omega
  have hbase2 : 4 * ((N + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (N + 5) := by
    calc
      4 * ((N + 3 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ (N + 3) := by
        gcongr
        exact_mod_cast aux_nat_le_two_pow (N + 3)
      _ = (2 : ℝ) ^ (N + 5) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
        rw [← pow_add]
        congr 1
        omega
  have hpow1 : Real.rpow (38 * ((m + 1 : ℕ) : ℝ)) ((m : ℝ) / 2) ≤
      (2 : ℝ) ^ ((N + 7) * N) := by
    calc
      Real.rpow (38 * ((m + 1 : ℕ) : ℝ)) ((m : ℝ) / 2) ≤
          Real.rpow ((2 : ℝ) ^ (N + 7)) ((m : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hbase1 (by positivity)
      _ ≤ Real.rpow ((2 : ℝ) ^ (N + 7)) (m : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le
        · exact one_le_pow₀ (by norm_num)
        · have : 0 ≤ (m : ℝ) := by positivity
          nlinarith
      _ = ((2 : ℝ) ^ (N + 7)) ^ m := Real.rpow_natCast _ m
      _ = (2 : ℝ) ^ ((N + 7) * m) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ ((N + 7) * N) := by
        apply pow_le_pow_right₀ (by norm_num)
        exact Nat.mul_le_mul_left _ hm
  have hpow2 : Real.rpow (4 * ((N + 3 : ℕ) : ℝ)) (((N + 2 : ℕ) : ℝ) / 2) ≤
      (2 : ℝ) ^ ((N + 5) * (N + 2)) := by
    calc
      Real.rpow (4 * ((N + 3 : ℕ) : ℝ)) (((N + 2 : ℕ) : ℝ) / 2) ≤
          Real.rpow ((2 : ℝ) ^ (N + 5)) (((N + 2 : ℕ) : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) hbase2 (by positivity)
      _ ≤ Real.rpow ((2 : ℝ) ^ (N + 5)) ((N + 2 : ℕ) : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le
        · exact one_le_pow₀ (by norm_num)
        · have : 0 ≤ (N : ℝ) := by positivity
          nlinarith
      _ = ((2 : ℝ) ^ (N + 5)) ^ (N + 2) := Real.rpow_natCast _ _
      _ = (2 : ℝ) ^ ((N + 5) * (N + 2)) := by rw [← pow_mul]
  unfold C_gaussianBumpDecay
  calc
    Real.rpow (38 * ((m + 1 : ℕ) : ℝ)) ((m : ℝ) / 2) *
        Real.rpow (4 * (((N + 2) + 1 : ℕ) : ℝ)) (((N + 2 : ℕ) : ℝ) / 2) ≤
      (2 : ℝ) ^ ((N + 7) * N) * (2 : ℝ) ^ ((N + 5) * (N + 2)) := by
        simpa [Nat.add_assoc] using
          (mul_le_mul hpow1 hpow2 (Real.rpow_nonneg (by positivity) _)
            (by positivity : 0 ≤ (2 : ℝ) ^ ((N + 7) * N)))
    _ = (2 : ℝ) ^ (2 * N ^ 2 + 14 * N + 10) := by
      rw [← pow_add]
      congr 1
      ring
end Auto
