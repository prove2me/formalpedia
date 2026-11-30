-- Prove2me | solution 1 for Auto.aux_gammaGaussian_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:43:11.040122+00:00
-- url     : https://prove2.me/submissions/bde18723-c62f-4c6e-84e5-b245b06aadb2

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_dd.Thm_Auto_aux_gaussianRescale_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) :
    0 ≤ gammaGaussian γ i j v := by
  unfold gammaGaussian twoDimensionalGaussian
  exact mul_nonneg
    (aux_gaussianRescale_nonneg ((γ.scales_spaced i 0 j).1) _)
    (aux_gaussianRescale_nonneg ((γ.scales_spaced i 1 j).1) _)
end Auto
