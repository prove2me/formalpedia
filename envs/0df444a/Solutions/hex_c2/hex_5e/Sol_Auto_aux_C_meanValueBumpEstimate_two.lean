-- Prove2me | solution 1 for Auto.aux_C_meanValueBumpEstimate_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:17:52.075024+00:00
-- url     : https://prove2.me/submissions/d1c5c738-38a1-4ccf-8484-c3aa38e533bc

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
theorem _root_.solution :
    C_meanValueBumpEstimate 2 = 8 := by
  let q : ℝ := (2 * Real.pi)⁻¹
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hqle : q ≤ 1 / 6 := by
    dsimp [q]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (by nlinarith [Real.pi_gt_three] : 0 < 2 * Real.pi)).2
    nlinarith [Real.pi_gt_three]
  have hpow : (1 + q) ^ 2 ≤ 2 := by
    calc
      (1 + q) ^ 2 ≤ (7 / 6 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ 2 := by norm_num
  rw [C_meanValueBumpEstimate]
  change (2 : ℝ) ^ 2 * max 2 ((1 + q) ^ 2) = 8
  rw [max_eq_left hpow]
  norm_num
end Auto
