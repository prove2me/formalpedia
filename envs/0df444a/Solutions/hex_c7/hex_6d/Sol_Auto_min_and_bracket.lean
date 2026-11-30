-- Prove2me | solution 1 for Auto.min_and_bracket
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:10:41.268426+00:00
-- url     : https://prove2.me/submissions/d9793974-2865-427b-b32b-d25ec827dc86

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (_hN : 1 ≤ N) (x : ℝ) :
    min 1 (|x|⁻¹ ^ N) ≤ (2 : ℝ) ^ N * (bracketBump x) ^ N := by
  rw [bracketBump]
  have hden : 0 < 1 + |x| := by positivity
  rw [show (2 : ℝ) ^ N * (1 + |x|)⁻¹ ^ N = (2 / (1 + |x|)) ^ N by
    rw [div_eq_mul_inv, mul_pow]]
  by_cases hx : |x| ≤ 1
  · have hbase : 1 ≤ 2 / (1 + |x|) := by
      apply (le_div_iff₀ hden).2
      linarith
    calc
      min 1 (|x|⁻¹ ^ N) ≤ 1 := min_le_left _ _
      _ ≤ (2 / (1 + |x|)) ^ N := one_le_pow₀ hbase
  · have hx' : 1 ≤ |x| := le_of_not_ge hx
    have hxpos : 0 < |x| := lt_of_lt_of_le (by norm_num) hx'
    have hbase : |x|⁻¹ ≤ 2 / (1 + |x|) := by
      field_simp [ne_of_gt hxpos, ne_of_gt hden]
      nlinarith
    calc
      min 1 (|x|⁻¹ ^ N) ≤ |x|⁻¹ ^ N := min_le_right _ _
      _ ≤ (2 / (1 + |x|)) ^ N := by gcongr
end Auto
