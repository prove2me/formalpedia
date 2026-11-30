-- Prove2me | solution 1 for Auto.aux_twoDimensionalGaussian_le_gaussianBumpProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:17:08.487572+00:00
-- url     : https://prove2.me/submissions/17208eb8-c2a6-4f54-8abe-c712174cc555

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_dd.Thm_Auto_aux_gaussianRescale_nonneg
public import Theorems.hex_6f.hex_5e.Thm_Auto_aux_C_gaussianBumpDecay_nonneg
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg
public import Theorems.hex_f1.hex_45.Thm_Auto_gaussianRescale_le_C_gaussianBumpDecay_zero_two


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (t : Fin 2 → ℝ)
    (ht : ∀ r : Fin 2, 0 < t r) (u : Fin 2) (v : RealPlane) :
    twoDimensionalGaussian t u v ≤ C_gaussianBumpDecay 0 2 ^ 2 *
      (scaledBracketBump 2 (t 0) (W u v).1 *
        scaledBracketBump 2 (t 1) (W u v).2) := by
  unfold twoDimensionalGaussian
  have hC : 0 ≤ C_gaussianBumpDecay 0 2 := by
    exact aux_C_gaussianBumpDecay_nonneg 0 2
  rw [← abs_of_nonneg (aux_gaussianRescale_nonneg (ht 0) _),
    ← abs_of_nonneg (aux_gaussianRescale_nonneg (ht 1) _)]
  calc
    |gaussianRescale (t 0) (W u v).1| *
        |gaussianRescale (t 1) (W u v).2| ≤
        (C_gaussianBumpDecay 0 2 * scaledBracketBump 2 (t 0) (W u v).1) *
          (C_gaussianBumpDecay 0 2 * scaledBracketBump 2 (t 1) (W u v).2) :=
      mul_le_mul
        (gaussianRescale_le_C_gaussianBumpDecay_zero_two (ht 0))
        (gaussianRescale_le_C_gaussianBumpDecay_zero_two (ht 1))
        (abs_nonneg _) (mul_nonneg hC
          (aux_scaledBracketBump_nonneg 2 (ht 0) _))
    _ = C_gaussianBumpDecay 0 2 ^ 2 *
        (scaledBracketBump 2 (t 0) (W u v).1 *
          scaledBracketBump 2 (t 1) (W u v).2) := by ring
end Auto
