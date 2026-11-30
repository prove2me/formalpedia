-- Prove2me | solution 1 for Auto.rho_cmean_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:59:33.787782+00:00
-- url     : https://prove2.me/submissions/8267a0b9-4c16-41ba-87e8-97801a9d2272

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg
public import Theorems.hex_a4.hex_18.Thm_Auto_aux_le_maxUpTo


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) :
    0 ≤ C_meanFourScaleGaussianKernel N := by
  unfold C_meanFourScaleGaussianKernel
  apply add_nonneg
  · apply mul_nonneg
    · apply mul_nonneg
      · norm_num
      · unfold C_meanValueBumpEstimate
        positivity
    · exact (aux_C_gaussianBumpEstimate_nonneg 0).trans
        (aux_le_maxUpTo C_gaussianBumpEstimate (Nat.zero_le _))
  · apply mul_nonneg
    · apply mul_nonneg
      · norm_num
      · unfold C_meanValueBumpEstimate
        positivity
    · have hzero : 0 ≤ (2 : ℝ) ^ 0 * C_secondGaussianEstimate 0 := by
        simpa using aux_C_secondGaussianEstimate_nonneg 0
      exact hzero.trans
        (aux_le_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l)
          (Nat.zero_le _))
end Auto
