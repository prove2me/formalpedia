-- Prove2me | solution 1 for Auto.aux_faaDiBruno_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:06:15.458256+00:00
-- url     : https://prove2.me/submissions/e8f469ef-1054-4ee3-9cc7-1443eef69d0c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_52.hex_88.Thm_Auto_aux_C_derivativeEstimateForG_nonneg
public import Theorems.hex_6f.hex_5e.Thm_Auto_aux_C_gaussianBumpDecay_nonneg
public import Theorems.hex_80.hex_44.Thm_Auto_aux_faaDiBruno_scale_tail
public import Theorems.hex_5a.hex_66.Thm_Auto_aux_faaDiBruno_scaledGaussian_range
public import Theorems.hex_ef.hex_7a.Thm_Auto_aux_faaDiBruno_zero_cancellation
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos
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
theorem _root_.solution {nu t xi : ℝ}
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (ht : Real.sqrt 3 / 2 ≤ t) (hxi : 1 / 2 ≤ |xi|) :
    |iteratedDeriv 0 (fun y : ℝ => (1 - Auto.gaussian (t * y)) ^ nu - 1) xi| ≤
      C_faaDiBruno 0 * |xi|⁻¹ ^ 2 := by
  let z : ℝ := Auto.gaussian (t * xi)
  let b : ℝ := bracketBump (t * xi)
  have hz : z ∈ Set.Icc (0 : ℝ) (Real.exp (-3 * Real.pi / 16)) := by
    simpa [z] using aux_faaDiBruno_scaledGaussian_range ht hxi
  have hgauss : z ≤ C_gaussianBumpDecay 0 2 * b ^ 2 := by
    have h := gaussianBumpDecay (t * xi) 0 2
    simpa [z, b, abs_of_pos (aux_gaussian_pos _)] using h
  have hscale : b ^ 2 ≤ 2 * |xi|⁻¹ ^ 2 := by
    simpa [b] using aux_faaDiBruno_scale_tail 0 ht hxi
  rw [iteratedDeriv_zero]
  change |(1 - z) ^ nu - 1| ≤ C_faaDiBruno 0 * |xi|⁻¹ ^ 2
  calc
    |(1 - z) ^ nu - 1| ≤ C_derivativeEstimateForG 0 * z :=
      aux_faaDiBruno_zero_cancellation hnu hz
    _ ≤ C_derivativeEstimateForG 0 *
        (C_gaussianBumpDecay 0 2 * b ^ 2) :=
      mul_le_mul_of_nonneg_left hgauss (aux_C_derivativeEstimateForG_nonneg 0)
    _ = (C_derivativeEstimateForG 0 * C_gaussianBumpDecay 0 2) * b ^ 2 := by
      ring
    _ ≤ (C_derivativeEstimateForG 0 * C_gaussianBumpDecay 0 2) *
        (2 * |xi|⁻¹ ^ 2) := by
      apply mul_le_mul_of_nonneg_left hscale
      exact mul_nonneg (aux_C_derivativeEstimateForG_nonneg 0)
        (aux_C_gaussianBumpDecay_nonneg 0 2)
    _ = C_faaDiBruno 0 * |xi|⁻¹ ^ 2 := by
      simp [C_faaDiBruno]
      ring
end Auto
