-- Prove2me | solution 1 for Auto.aux_norm_iteratedDeriv_standardBumpMultiplier_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:56:25.103147+00:00
-- url     : https://prove2.me/submissions/ccc10943-9f89-4a88-aece-1ec930d4df47

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_10.hex_8c.Thm_Auto_aux_iteratedDeriv_standardBumpMultiplier
public import Theorems.hex_9b.hex_88.Thm_Auto_aux_descFactorial_le_two_pow

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (m q : ℕ) (x : ℝ)
    (hx : |x| ≤ 1) :
    ‖iteratedDeriv q
      (fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ m) x‖ ≤
      (2 : ℝ) ^ (4 * m + q ^ 2) := by
  rw [aux_iteratedDeriv_standardBumpMultiplier, norm_mul, norm_mul, norm_pow]
  have hfac : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul]
    norm_num [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hfac, norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hpi : 2 * Real.pi ≤ (2 : ℝ) ^ 3 := by
    norm_num
    linarith [Real.pi_lt_four]
  have hdesc : (m.descFactorial q : ℝ) ≤ (2 : ℝ) ^ (m + q ^ 2) := by
    exact_mod_cast aux_descFactorial_le_two_pow m q
  have habs : |x| ^ (m - q) ≤ 1 := by
    exact pow_le_one₀ (abs_nonneg x) hx
  calc
    (2 * Real.pi) ^ m * ↑(m.descFactorial q) * |x| ^ (m - q) ≤
        ((2 : ℝ) ^ 3) ^ m * (2 : ℝ) ^ (m + q ^ 2) * 1 := by
          gcongr
    _ = (2 : ℝ) ^ (4 * m + q ^ 2) := by
      rw [← pow_mul, ← pow_add]
      ring
end Auto
