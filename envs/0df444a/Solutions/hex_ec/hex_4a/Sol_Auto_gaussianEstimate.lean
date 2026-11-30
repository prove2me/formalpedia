-- Prove2me | solution 1 for Auto.gaussianEstimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:01:21.214711+00:00
-- url     : https://prove2.me/submissions/5124a102-9453-45c6-8e73-b41a4cdd5932

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_31.hex_5d.Thm_Auto_aux_gaussianEstimate_iteratedDeriv
public import Theorems.hex_4d.hex_d0.Thm_Auto_aux_gaussianEstimate_inverseGaussian
public import Theorems.hex_94.hex_6d.Thm_Auto_aux_gaussianEstimate_coeff_nonneg
public import Theorems.hex_f8.hex_2e.Thm_Auto_aux_gaussianEstimate_polynomial_abs_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (xi : ℝ) (hxi : |xi| ≤ 1) :
    |iteratedDeriv N (fun y : ℝ => (Auto.gaussian y)⁻¹) xi| ≤
      C_gaussianEstimate N := by
  have hinv : (fun y : ℝ => (Auto.gaussian y)⁻¹) =
      fun y : ℝ => Real.exp (Real.pi * y ^ 2) := by
    funext y
    exact aux_gaussianEstimate_inverseGaussian y
  rw [hinv, aux_gaussianEstimate_iteratedDeriv]
  have hsqabs : |xi| ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg xi) (by norm_num)).2 hxi
  have hsq : xi ^ 2 ≤ 1 := by
    nlinarith [sq_abs xi]
  have hExp : Real.exp (Real.pi * xi ^ 2) ≤ Real.exp Real.pi := by
    apply Real.exp_le_exp.mpr
    simpa using mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
  have hsum : 0 ≤ ∑ l ∈ Finset.range (N / 2 + 1), aux_gaussianEstimate_coeff N l := by
    apply Finset.sum_nonneg
    intro l _
    exact aux_gaussianEstimate_coeff_nonneg N l
  calc
    |aux_gaussianEstimate_polynomial N xi * Real.exp (Real.pi * xi ^ 2)| =
        |aux_gaussianEstimate_polynomial N xi| * Real.exp (Real.pi * xi ^ 2) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ (∑ l ∈ Finset.range (N / 2 + 1), aux_gaussianEstimate_coeff N l) *
        Real.exp Real.pi :=
      mul_le_mul (aux_gaussianEstimate_polynomial_abs_bound N xi hxi) hExp
        (Real.exp_nonneg _) hsum
    _ = C_gaussianEstimate N := by
      unfold C_gaussianEstimate aux_gaussianEstimate_coeff
      ring
end Auto
