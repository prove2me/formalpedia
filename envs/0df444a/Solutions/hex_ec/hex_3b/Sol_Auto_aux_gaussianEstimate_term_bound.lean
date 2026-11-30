-- Prove2me | solution 1 for Auto.aux_gaussianEstimate_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:00:43.479584+00:00
-- url     : https://prove2.me/submissions/59bd901b-e6d1-4bf4-80e7-e856db9b6b00

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8a.hex_1f.Thm_Auto_aux_factorial_le_two_pow_sq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) :
    (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)) *
        (2 : ℝ) ^ (n - 2 * k) * Real.pi ^ (n - k) ≤
      (2 : ℝ) ^ (n ^ 2 + 3 * n) := by
  have hden : 1 ≤ (k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ) := by
    apply one_le_mul_of_one_le_of_one_le <;>
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hquot : (n.factorial : ℝ) /
      ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)) ≤ n.factorial :=
    div_le_self (by positivity) hden
  have hfac : (n.factorial : ℝ) ≤ (2 : ℝ) ^ (n ^ 2) := by
    exact_mod_cast aux_factorial_le_two_pow_sq n
  have htwo : (2 : ℝ) ^ (n - 2 * k) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hpiSmall : Real.pi ^ (n - k) ≤ (4 : ℝ) ^ (n - k) :=
    pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le _
  have hpi : Real.pi ^ (n - k) ≤ (4 : ℝ) ^ n :=
    hpiSmall.trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  calc
    (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)) *
        (2 : ℝ) ^ (n - 2 * k) * Real.pi ^ (n - k) ≤
        (n.factorial : ℝ) * (2 : ℝ) ^ n * (4 : ℝ) ^ n := by gcongr
    _ ≤ (2 : ℝ) ^ (n ^ 2) * (2 : ℝ) ^ n * (4 : ℝ) ^ n := by gcongr
    _ = (2 : ℝ) ^ (n ^ 2 + 3 * n) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
end Auto
