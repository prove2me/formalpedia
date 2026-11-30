-- Prove2me | solution 1 for Auto.aux_faaDiBruno_scaledGaussian_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:06:02.350445+00:00
-- url     : https://prove2.me/submissions/18f8a2df-113d-4ee0-83f3-e83f05563d29

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_45.hex_85.Thm_Auto_aux_faaDiBruno_scaledGaussian_iteratedDeriv
public import Theorems.hex_06.hex_58.Thm_Auto_gaussianBumpDecay


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N k : ℕ) {t xi : ℝ} (ht : 0 ≤ t) :
    |iteratedDeriv k (fun y : ℝ => Auto.gaussian (t * y)) xi| ≤
      t ^ k * C_gaussianBumpDecay k (N + 2) * bracketBump (t * xi) ^ (N + 2) := by
  rw [aux_faaDiBruno_scaledGaussian_iteratedDeriv, abs_mul,
    abs_of_nonneg (pow_nonneg ht _)]
  calc
    t ^ k * |iteratedDeriv k Auto.gaussian (t * xi)| ≤
        t ^ k * (C_gaussianBumpDecay k (N + 2) * bracketBump (t * xi) ^ (N + 2)) :=
      mul_le_mul_of_nonneg_left (gaussianBumpDecay (t * xi) k (N + 2))
        (pow_nonneg ht _)
    _ = t ^ k * C_gaussianBumpDecay k (N + 2) * bracketBump (t * xi) ^ (N + 2) := by
      ring
end Auto
