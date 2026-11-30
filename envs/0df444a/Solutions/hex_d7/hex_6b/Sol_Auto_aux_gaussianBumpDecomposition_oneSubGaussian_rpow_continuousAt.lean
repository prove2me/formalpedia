-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_oneSubGaussian_rpow_continuousAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:11:24.874283+00:00
-- url     : https://prove2.me/submissions/d692feaa-cba0-4ffb-adeb-337ab0bcb2fd

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_58.hex_63.Thm_Auto_aux_gaussianBumpDecomposition_oneSubGaussian_pos
public import Theorems.hex_9c.hex_13.Thm_Auto_gaussian_continuous


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t nu x : ℝ}
    (ht : 0 < t) (hx : x ≠ 0) :
    ContinuousAt (fun y : ℝ => (1 - Auto.gaussian (t * y)) ^ nu) x := by
  have hdiff : ContinuousAt (fun y : ℝ => 1 - Auto.gaussian (t * y)) x :=
    (continuous_const.sub (gaussian_continuous.comp (by fun_prop))).continuousAt
  have houter := Real.continuousAt_rpow_const (1 - Auto.gaussian (t * x)) nu
    (Or.inl (ne_of_gt (aux_gaussianBumpDecomposition_oneSubGaussian_pos ht hx)))
  simpa only [Function.comp_def] using houter.comp
    (f := fun y : ℝ => 1 - Auto.gaussian (t * y)) hdiff
end Auto
