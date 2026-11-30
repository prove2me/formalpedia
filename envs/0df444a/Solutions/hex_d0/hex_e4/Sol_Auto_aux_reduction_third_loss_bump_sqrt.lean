-- Prove2me | solution 1 for Auto.aux_reduction_third_loss_bump_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:39:02.52807+00:00
-- url     : https://prove2.me/submissions/c8a97441-67cd-4c2a-8aec-42a39320c7ab

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_21.hex_56.Thm_Auto_aux_reduction_one_third_times_bump_eq
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (t p : ℝ) (ht : 0 < t) :
    Real.rpow (1 + t⁻¹ * |p|) (1 / 3 : ℝ) *
      scaledBracketBumpReal (3 / 2 : ℝ) t (-Real.sqrt 2 * p) ≤
    scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * p) := by
  have hsqrt : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  have hsqrt_one : 1 ≤ Real.sqrt (2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hbase : 1 + t⁻¹ * |p| ≤ 1 + t⁻¹ * |Real.sqrt 2 * p| := by
    rw [abs_mul, abs_of_nonneg hsqrt]
    gcongr
    simpa using mul_le_mul_of_nonneg_right hsqrt_one (abs_nonneg p)
  have hroot : Real.rpow (1 + t⁻¹ * |p|) (1 / 3 : ℝ) ≤
      Real.rpow (1 + t⁻¹ * |Real.sqrt 2 * p|) (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  have hB : 0 ≤ scaledBracketBumpReal (3 / 2 : ℝ) t (-Real.sqrt 2 * p) :=
    aux_scaledBracketBumpReal_nonneg _ _ _ ht
  have hneg : scaledBracketBumpReal (3 / 2 : ℝ) t (-Real.sqrt 2 * p) =
      scaledBracketBumpReal (3 / 2 : ℝ) t (Real.sqrt 2 * p) := by
    rw [show -Real.sqrt 2 * p = -(Real.sqrt 2 * p) by ring,
      aux_scaledBracketBumpReal_neg]
  calc
    Real.rpow (1 + t⁻¹ * |p|) (1 / 3 : ℝ) *
        scaledBracketBumpReal (3 / 2 : ℝ) t (-Real.sqrt 2 * p) ≤
      Real.rpow (1 + t⁻¹ * |Real.sqrt 2 * p|) (1 / 3 : ℝ) *
        scaledBracketBumpReal (3 / 2 : ℝ) t (-Real.sqrt 2 * p) :=
      mul_le_mul_of_nonneg_right hroot hB
    _ = Real.rpow (1 + t⁻¹ * |Real.sqrt 2 * p|) (1 / 3 : ℝ) *
        scaledBracketBumpReal (3 / 2 : ℝ) t (Real.sqrt 2 * p) := by rw [hneg]
    _ = scaledBracketBumpReal (7 / 6 : ℝ) t (Real.sqrt 2 * p) :=
      aux_reduction_one_third_times_bump_eq t (Real.sqrt 2 * p) ht
end Auto
