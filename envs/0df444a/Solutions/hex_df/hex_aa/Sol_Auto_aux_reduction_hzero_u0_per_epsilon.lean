-- Prove2me | solution 1 for Auto.aux_reduction_hzero_u0_per_epsilon
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:49:36.101719+00:00
-- url     : https://prove2.me/submissions/67a66cfd-c7bd-4f4a-882e-c04ab45f0358

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_6f.hex_95.Thm_Auto_aux_reduction_hzero_mixed_zero
public import Theorems.hex_3b.hex_e8.Thm_Auto_aux_reduction_hzero_mixed_one
public import Theorems.hex_5f.hex_8e.Thm_Auto_aux_reduction_hzero_u0_base

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (d t0 t1 w0 w1 : ℝ)
    (hd : 0 < d) (ht0 : 0 < t0) (ht1 : 0 < t1) :
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) ≤
      (2 : ℝ) ^ (9 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * w1)) := by
  have hbase := aux_reduction_hzero_u0_base d t0 t1 w0 w1 hd ht0 ht1
  have hmix0 := aux_reduction_hzero_mixed_zero (max d t0) t1 w0 w1
    (lt_max_of_lt_left hd) ht1
  have hmix1 := aux_reduction_hzero_mixed_one (max d t1) t0 w0 w1
    (lt_max_of_lt_left hd) ht0
  calc
    (∫ p : ℝ, scaledBracketBumpReal (7 / 6 : ℝ) d (w0 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t0 (w1 + p) *
      scaledBracketBumpReal (7 / 6 : ℝ) t1 (w1 - p)) ≤
        (2 : ℝ) ^ (6 : ℕ) *
          (scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (w0 - w1) *
              scaledBracketBumpReal (7 / 6 : ℝ) t1 w1 +
            scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) (w0 + w1) *
              scaledBracketBumpReal (7 / 6 : ℝ) t0 w1) := hbase
    _ ≤ (2 : ℝ) ^ (6 : ℕ) *
          (8 * (scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (w0 - w1) *
              scaledBracketBumpReal (7 / 6 : ℝ) t1 (w0 + w1) +
            scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1)) +
          8 * (scaledBracketBumpReal (7 / 6 : ℝ) t0 (w0 - w1) *
              scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) (w0 + w1) +
            scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) (Real.sqrt 2 * w0) *
              scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * w1))) :=
      mul_le_mul_of_nonneg_left (add_le_add hmix0 hmix1) (by positivity)
    _ = (2 : ℝ) ^ (9 : ℕ) *
        (scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) t0 (w0 - w1) *
            scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) (w0 + w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) (max d t0) (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t1 (Real.sqrt 2 * w1) +
          scaledBracketBumpReal (7 / 6 : ℝ) (max d t1) (Real.sqrt 2 * w0) *
            scaledBracketBumpReal (7 / 6 : ℝ) t0 (Real.sqrt 2 * w1)) := by
      norm_num
      ring
end Auto
