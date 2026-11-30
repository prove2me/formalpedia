-- Prove2me | solution 1 for Auto.aux_gaussianDomination_dyadic_argument_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:19:22.166173+00:00
-- url     : https://prove2.me/submissions/dcfdd11c-71c9-4843-8b85-5803b34b0a80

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
theorem _root_.solution (s x : ℝ) (hs : 0 < s) (m : ℕ)
    (hy : |s⁻¹ * x| ≤ (2 : ℝ) ^ m) :
    |(((2 : ℝ) ^ m * s)⁻¹ * x)| ≤ 1 := by
  have hp : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) _
  have hrewrite : ((2 : ℝ) ^ m * s)⁻¹ * x = ((2 : ℝ) ^ m)⁻¹ * (s⁻¹ * x) := by
    field_simp [hp.ne', hs.ne']
  rw [hrewrite, abs_mul, abs_inv, abs_of_pos hp]
  calc
    ((2 : ℝ) ^ m)⁻¹ * |s⁻¹ * x| ≤ ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hp.le)
    _ = 1 := inv_mul_cancel₀ hp.ne'
end Auto
