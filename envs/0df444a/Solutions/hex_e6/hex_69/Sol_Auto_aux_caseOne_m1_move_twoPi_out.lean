-- Prove2me | solution 1 for Auto.aux_caseOne_m1_move_twoPi_out
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:55.590598+00:00
-- url     : https://prove2.me/submissions/3902e901-0565-4f20-95ee-13a9f0768590

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {A lambda y B : ℝ}
    (hA : 0 ≤ A) (_hlambda : 0 < lambda) (hB : 0 ≤ B) :
    A * min 1 (2 * Real.pi * lambda⁻¹ * |y|) * B ≤
      (2 * Real.pi * A) * min 1 (lambda⁻¹ * |y|) * B := by
  have hmin : min 1 (2 * Real.pi * (lambda⁻¹ * |y|)) ≤
      2 * Real.pi * min 1 (lambda⁻¹ * |y|) := by
    have hpi : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    by_cases h : 1 ≤ lambda⁻¹ * |y|
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by nlinarith)
    · have h' : lambda⁻¹ * |y| ≤ 1 := le_of_not_ge h
      rw [min_eq_right h']
      exact min_le_right _ _
  calc
    A * min 1 (2 * Real.pi * lambda⁻¹ * |y|) * B =
        A * min 1 (2 * Real.pi * (lambda⁻¹ * |y|)) * B := by ring_nf
    _ ≤ A * (2 * Real.pi * min 1 (lambda⁻¹ * |y|)) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hA) hB
    _ = (2 * Real.pi * A) * min 1 (lambda⁻¹ * |y|) * B := by ring
end Auto
