-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_scaledSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:17:35.053133+00:00
-- url     : https://prove2.me/submissions/8bde9921-6119-4d95-b808-5554f7cbaedb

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
theorem _root_.solution {f : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hsupp : tsupport f ⊆ Set.Icc (-1 : ℝ) 1) :
    HasCompactSupport (fun x : ℝ => f (a * x)) := by
  apply HasCompactSupport.intro (K := Set.Icc (-(a⁻¹)) a⁻¹)
  · exact isCompact_Icc
  · intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    apply hx
    have hax : a * x ∈ Set.Icc (-1 : ℝ) 1 := hsupp hmem
    constructor
    · rw [show -(a⁻¹) = (-1 : ℝ) / a by field_simp]
      apply (div_le_iff₀ ha).mpr
      simpa [mul_comm] using hax.1
    · rw [show a⁻¹ = (1 : ℝ) / a by field_simp]
      apply (le_div_iff₀ ha).mpr
      simpa [mul_comm] using hax.2
end Auto
