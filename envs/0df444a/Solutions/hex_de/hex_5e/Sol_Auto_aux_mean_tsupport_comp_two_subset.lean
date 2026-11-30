-- Prove2me | solution 1 for Auto.aux_mean_tsupport_comp_two_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:20:08.990856+00:00
-- url     : https://prove2.me/submissions/e89c9556-19a4-46f7-b2d9-90b66a59bb86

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
theorem _root_.solution (phiHat : ℝ → ℂ)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1) :
    tsupport (fun xi : ℝ => phiHat (2 * xi)) ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  change closure (Function.support (fun xi : ℝ => phiHat (2 * xi))) ⊆
    Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  apply closure_minimal
  · intro xi hxi
    by_contra hxiIcc
    apply hxi
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hscaled := hsupp hmem
    have hinterval : xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      constructor <;> linarith [hscaled.1, hscaled.2]
    exact (hxiIcc hinterval).elim
  · exact isClosed_Icc
end Auto
