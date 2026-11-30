-- Prove2me | solution 1 for Auto.aux_standardBumpMultiplier_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:00:01.377519+00:00
-- url     : https://prove2.me/submissions/4cdee57d-b242-485e-947e-32f31b1eea50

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
theorem _root_.solution (m : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ m) := by
  have hlin : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ)) := by
    simpa only [Complex.ofRealCLM_apply, smul_eq_mul] using
      (Complex.ofRealCLM.contDiff.const_smul (2 * (Real.pi : ℂ) * Complex.I))
  exact hlin.pow m
end Auto
