-- Prove2me | solution 1 for PebblingLean.Hypercube.PaperParameters.right_standard_chernoff_log_le_of_width_exponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T06:14:30.293839+00:00
-- url     : https://prove2.me/submissions/5a3e8883-1bb0-42e0-a88a-09cde5a5c385

module
public import Definitions.hex_fe.hex_01.Def_LeanPool_PebblingLean_UpperBoundLoss
public import Definitions.hex_3c.hex_8b.Def_LeanPool_PebblingLean_LowerBound
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Definitions.hex_98.hex_48.Def_LeanPool_PebblingLean_UpperBoundParameters
public import Theorems.hex_7a.hex_e8.Thm_PebblingLean_Hypercube_PaperParameters_third_add_width_sub_one_le_rOut_real
public import Theorems.hex_af.hex_7e.Thm_PebblingLean_Hypercube_PaperParameters_bernoulli_third_right_log_le_quadratic
public import Theorems.hex_61.hex_01.Thm_PebblingLean_Hypercube_PaperParameters_annulusChernoffLambda_nonneg
public import Theorems.hex_76.hex_c9.Thm_PebblingLean_Graph_Walk_length_append
public import Theorems.hex_d3.hex_e7.Thm_PebblingLean_Graph_Walk_length_reverse
public import Theorems.hex_b5.hex_29.Thm_PebblingLean_Hypercube_fromDiffSet_empty
public import Theorems.hex_bf.hex_59.Thm_PebblingLean_Hypercube_mem_annulus
public import Theorems.hex_05.hex_90.Thm_PebblingLean_Pebbling_fibersDistribution_apply
public import Theorems.hex_82.hex_e4.Thm_PebblingLean_Pebbling_moveDistribution_apply_from
public import Theorems.hex_1b.hex_dc.Thm_PebblingLean_Pebbling_moveDistribution_apply_of_ne
public import Theorems.hex_86.hex_74.Thm_PebblingLean_Pebbling_moveDistribution_apply_to
public import Theorems.hex_77.hex_4c.Thm_PebblingLean_Pebbling_single_apply_ne
public import Theorems.hex_d2.hex_bb.Thm_PebblingLean_Pebbling_single_apply_self
public import Theorems.hex_5a.hex_28.Thm_PebblingLean_Pebbling_size_single
public import Theorems.hex_a6.hex_3a.Thm_PebblingLean_Pebbling_size_zero
public import Theorems.hex_14.hex_17.Thm_PebblingLean_Pebbling_sliceDistribution_apply_off
public import Theorems.hex_bc.hex_bb.Thm_PebblingLean_Pebbling_sliceDistribution_apply_on
public import Theorems.hex_0f.hex_d3.Thm_PebblingLean_Pebbling_twoPoint_apply_left
public import Theorems.hex_4a.hex_84.Thm_PebblingLean_Pebbling_twoPoint_apply_ne
public import Theorems.hex_a2.hex_b5.Thm_PebblingLean_Pebbling_twoPoint_apply_right
public import Theorems.hex_94.hex_71.Thm_PebblingLean_Pebbling_weight_zero
attribute [local simp] PebblingLean.Graph.Walk.length_append
attribute [local simp] PebblingLean.Graph.Walk.length_reverse
attribute [local simp] PebblingLean.Hypercube.fromDiffSet_empty
attribute [local simp] PebblingLean.Hypercube.mem_annulus
attribute [local simp] PebblingLean.Pebbling.fibersDistribution_apply
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_from
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_of_ne
attribute [local simp] PebblingLean.Pebbling.moveDistribution_apply_to
attribute [local simp] PebblingLean.Pebbling.single_apply_ne
attribute [local simp] PebblingLean.Pebbling.single_apply_self
attribute [local simp] PebblingLean.Pebbling.size_single
attribute [local simp] PebblingLean.Pebbling.size_zero
attribute [local simp] PebblingLean.Pebbling.sliceDistribution_apply_off
attribute [local simp] PebblingLean.Pebbling.sliceDistribution_apply_on
attribute [local simp] PebblingLean.Pebbling.twoPoint_apply_left
attribute [local simp] PebblingLean.Pebbling.twoPoint_apply_ne
attribute [local simp] PebblingLean.Pebbling.twoPoint_apply_right
attribute [local simp] PebblingLean.Pebbling.weight_zero


section
@[expose] public section
namespace PebblingLean
namespace Hypercube
namespace PaperParameters
private theorem chernoff_right_quadratic_le {a w : ℝ} (ha : 0 ≤ a) (hw : 9 ≤ w) :
    let lam := 3 * w / (a + 1);
    -(lam * (a / 3 + w - 1)) + a * (lam / 3 + (13 / 54) * lam ^ 2) ≤
      -((1 / 2) * (w ^ 2 / (a + 1))) := by
  have hden : 0 < a + 1 := by positivity
  have hproduct : 0 ≤ (2 * a + 15) * (w - 9) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hw)
  dsimp
  field_simp [hden.ne']
  ring_nf
  nlinarith only [hproduct]
end PaperParameters
end Hypercube
end PebblingLean
end
end

set_option autoImplicit true
@[expose] public section
public section
open PebblingLean
open PebblingLean.Hypercube
open PebblingLean.Hypercube.PaperParameters
namespace PebblingLean.Hypercube.PaperParameters
theorem _root_.solution
    {A K : ℝ} {n : ℕ} {E : ℝ}
    (hwidth : 9 ≤ (annulusWidth A K n : ℝ))
    (hlam_le_one : annulusChernoffLambda A K n ≤ 1)
    (hE :
      E ≤ (1 / 2) *
        ((annulusWidth A K n : ℝ) ^ 2 / ((splitA K n : ℝ) + 1))) :
    -(annulusChernoffLambda A K n * (rOut A K n : ℝ)) +
        (splitA K n : ℝ) *
          Real.log (((1 : ℝ) / 3) *
              Real.exp (annulusChernoffLambda A K n) +
            ((2 : ℝ) / 3)) ≤ -E := by
  let lam := annulusChernoffLambda A K n
  let a : ℝ := splitA K n
  let w : ℝ := annulusWidth A K n
  have hlam0 : 0 ≤ lam := annulusChernoffLambda_nonneg A K n
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hrOut : a / 3 + w - 1 ≤ (rOut A K n : ℝ) :=
    third_add_width_sub_one_le_rOut_real
  have hlog := bernoulli_third_right_log_le_quadratic hlam0 hlam_le_one
  calc
    _ ≤ -(lam * (a / 3 + w - 1)) + a * (lam / 3 + (13 / 54) * lam ^ 2) :=
      add_le_add (neg_le_neg (mul_le_mul_of_nonneg_left hrOut hlam0))
        (mul_le_mul_of_nonneg_left hlog ha)
    _ ≤ -((1 / 2) * (w ^ 2 / (a + 1))) := chernoff_right_quadratic_le ha hwidth
    _ ≤ -E := neg_le_neg hE
end PebblingLean.Hypercube.PaperParameters
