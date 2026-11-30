-- Prove2me | solution 1 for Auto.aux_derivativeEstimateForG_descPochhammer_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:35:28.486671+00:00
-- url     : https://prove2.me/submissions/b60749f3-fcfd-46bb-9778-89a6705346c7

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
theorem _root_.solution (N : ℕ) {nu : ℝ}
    (hnu : -1 ≤ nu) (hnu0 : nu ≤ 0) :
    |(descPochhammer ℝ N).eval nu| ≤ N.factorial := by
  induction N with
  | zero => norm_num
  | succ N ih =>
      rw [descPochhammer_succ_eval, abs_mul]
      have hterm_nonpos : nu - (N : ℝ) ≤ 0 := by
        have hN : (0 : ℝ) ≤ N := by positivity
        linarith
      have hterm : |nu - (N : ℝ)| ≤ (N.succ : ℝ) := by
        rw [abs_of_nonpos hterm_nonpos]
        push_cast
        linarith
      calc
        |(descPochhammer ℝ N).eval nu| * |nu - (N : ℝ)| ≤
            (N.factorial : ℝ) * (N.succ : ℝ) := by
          gcongr
        _ = (N.succ.factorial : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
end Auto
