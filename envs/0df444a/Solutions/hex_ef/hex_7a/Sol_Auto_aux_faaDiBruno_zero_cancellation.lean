-- Prove2me | solution 1 for Auto.aux_faaDiBruno_zero_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:41:02.084506+00:00
-- url     : https://prove2.me/submissions/2a02eecb-0db8-4c74-a634-27c4ab8c214c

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
theorem _root_.solution {nu z : ℝ}
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hz : z ∈ Set.Icc (0 : ℝ) (Real.exp (-3 * Real.pi / 16))) :
    |(1 - z) ^ nu - 1| ≤ C_derivativeEstimateForG 0 * z := by
  let a : ℝ := 1 - Real.exp (-3 * Real.pi / 16)
  have hexp : Real.exp (-3 * Real.pi / 16) < 1 := by
    rw [← Real.exp_zero, Real.exp_lt_exp]
    nlinarith [Real.pi_pos]
  have ha0 : 0 < a := by
    dsimp [a]
    linarith
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have : 0 < Real.exp (-3 * Real.pi / 16) := Real.exp_pos _
    linarith
  have hbase : a ≤ 1 - z := by
    dsimp [a]
    linarith [hz.2]
  have hbase0 : 0 < 1 - z := ha0.trans_le hbase
  have hbase1 : 1 - z ≤ 1 := by linarith [hz.1]
  have hpower : 1 ≤ (1 - z) ^ nu :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hbase0 hbase1 hnu.2.le
  have hcomp : (1 - z) ^ nu ≤ (1 - z) ^ (-1 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1
    linarith [hnu.1]
  have hscale : (1 - z) ^ (-1 : ℝ) ≤ a ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos ha0 hbase (by norm_num)
  rw [abs_of_nonneg (sub_nonneg.mpr hpower)]
  calc
    (1 - z) ^ nu - 1 ≤ (1 - z) ^ (-1 : ℝ) - 1 :=
      sub_le_sub_right hcomp 1
    _ = z * (1 - z)⁻¹ := by
      rw [Real.rpow_neg_one]
      field_simp
      ring
    _ ≤ z * a⁻¹ :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_neg_one] using hscale) hz.1
    _ = C_derivativeEstimateForG 0 * z := by
      simp [C_derivativeEstimateForG, a, Real.rpow_neg_one, mul_comm]
end Auto
