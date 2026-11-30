-- Prove2me | solution 1 for Auto.aux_standardBump_weighted_norm_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:08:34.472471+00:00
-- url     : https://prove2.me/submissions/72531496-f7ee-45eb-ad39-a6fd454dd9ca

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_5f.hex_19.Thm_Auto_aux_standardBump_aestronglyMeasurable
public import Theorems.hex_07.hex_5b.Thm_Auto_aux_standardBump_weighted_abs_le_majorant

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    Integrable (fun x : ℝ => |x| ^ N * ‖(standardBump x : ℂ)‖) := by
  let A : ℝ := 3 * (2 : ℝ) ^ ((N + 2) * (N + 2 - 1) / 2 + 2 * (N + 2))
  have hcast : AEStronglyMeasurable (fun x : ℝ => (standardBump x : ℂ)) volume :=
    Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
      aux_standardBump_aestronglyMeasurable
  apply Integrable.mono' (integrable_inv_one_add_sq.const_mul A)
  · exact ((continuous_abs.comp continuous_id).pow N).aestronglyMeasurable.mul hcast.norm
  · filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact aux_standardBump_weighted_abs_le_majorant N x
    · exact mul_nonneg (pow_nonneg (abs_nonneg x) N) (norm_nonneg _)
end Auto
