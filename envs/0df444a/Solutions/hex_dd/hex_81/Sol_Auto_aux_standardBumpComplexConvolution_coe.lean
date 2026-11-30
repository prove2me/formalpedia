-- Prove2me | solution 1 for Auto.aux_standardBumpComplexConvolution_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:15:57.56671+00:00
-- url     : https://prove2.me/submissions/6c5acf12-c204-47ea-b46d-4c88a697697f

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
theorem _root_.solution (f g : ℝ → ℝ)
    (hf : Integrable f) (hg : Integrable g)
    (hfnonneg : ∀ t, 0 ≤ f t) (hfle : ∀ t, f t ≤ 1) (x : ℝ) :
    ((fun t : ℝ => (f t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (fun t : ℝ => (g t : ℂ))) x =
      ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x : ℂ) := by
  rw [MeasureTheory.convolution_mul, MeasureTheory.convolution_mul]
  have hfg : Integrable (fun t : ℝ => f t * g (x - t)) := by
    refine (hg.comp_sub_left x).mono ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact hf.aestronglyMeasurable.mul (hg.comp_sub_left x).aestronglyMeasurable
    · calc
        ‖f t * g (x - t)‖ = ‖f t‖ * ‖g (x - t)‖ := norm_mul _ _
        _ ≤ 1 * ‖g (x - t)‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          rw [Real.norm_of_nonneg (hfnonneg t)]
          exact hfle t
        _ = ‖g (x - t)‖ := one_mul _
  simpa only [← Complex.ofReal_mul, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.integral_comp_comm hfg
end Auto
