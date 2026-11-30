-- Prove2me | solution 1 for Auto.aux_gammaGaussian_diagonal_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:36:16.278316+00:00
-- url     : https://prove2.me/submissions/a7659e24-3dde-46d1-bb77-b5a7207a8c9f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d7.hex_39.Thm_Auto_gaussianRescale_hasDerivAt


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ)
    (v : RealPlane) :
    DifferentiableAt ℝ (fun t : ℝ => gammaGaussian γ i j (v.1 + t, v.2 + t)) 0 := by
  unfold gammaGaussian twoDimensionalGaussian
  by_cases h : γ.orientation i = 0
  · unfold W
    simp only [h, ↓reduceIte, Fin.isValue]
    apply DifferentiableAt.mul
    · apply (gaussianRescale_hasDerivAt (γ.scales i 0 j) _).differentiableAt.comp 0
      fun_prop
    · apply (gaussianRescale_hasDerivAt (γ.scales i 1 j) _).differentiableAt.comp 0
      fun_prop
  · unfold W
    simp only [h, ↓reduceIte, Fin.isValue]
    apply DifferentiableAt.mul
    · apply (gaussianRescale_hasDerivAt (γ.scales i 0 j) _).differentiableAt.comp 0
      fun_prop
    · apply (gaussianRescale_hasDerivAt (γ.scales i 1 j) _).differentiableAt.comp 0
      fun_prop
end Auto
