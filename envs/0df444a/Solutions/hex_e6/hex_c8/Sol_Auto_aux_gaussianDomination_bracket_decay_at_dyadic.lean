-- Prove2me | solution 1 for Auto.aux_gaussianDomination_bracket_decay_at_dyadic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:19:22.708674+00:00
-- url     : https://prove2.me/submissions/e009f168-7ca2-41f3-9949-cb7887521883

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
theorem _root_.solution (N y : ℝ) (hN : 1 < N) (m : ℕ)
    (hm : 0 < m) (hlow : (2 : ℝ) ^ (m - 1) < y) :
    (1 + y) ^ (-N) ≤ Real.rpow 2 (-N * ((m : ℝ) - 1)) := by
  have hp : 0 < (2 : ℝ) ^ (m - 1) := pow_pos (by norm_num) _
  have hbase : (2 : ℝ) ^ (m - 1) ≤ 1 + y := by linarith
  have hraw : (1 + y) ^ (-N) ≤ ((2 : ℝ) ^ (m - 1)) ^ (-N) :=
    Real.rpow_le_rpow_of_nonpos hp hbase (by linarith)
  calc
    (1 + y) ^ (-N) ≤ ((2 : ℝ) ^ (m - 1)) ^ (-N) := hraw
    _ = Real.rpow 2 (-N * ((m : ℝ) - 1)) := by
      have hmone : 1 ≤ m := Nat.succ_le_iff.mpr hm
      rw [← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [Nat.cast_sub hmone]
      norm_num
      congr 1
      ring
end Auto
