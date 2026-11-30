-- Prove2me | solution 1 for Auto.hMultiplier_fourier_diagonal_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:58.701217+00:00
-- url     : https://prove2.me/submissions/d40ca023-0fd2-49aa-acb6-de841946b9f6

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_c8.hex_b5.Thm_Auto_sMultiplier_memW0
public import Theorems.hex_51.hex_dc.Thm_Auto_aux_gammaGaussian_fourier_diagonal
public import Theorems.hex_0a.hex_35.Thm_Auto_aux_sMultiplier_tensor_fourier_diagonal
public import Theorems.hex_4f.hex_c6.Thm_Auto_aux_fourierPlane_sub
public import Theorems.hex_0b.hex_1c.Thm_Auto_aux_gaussianDifference_fourier_diagonal
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod
public import Theorems.hex_4d.hex_89.Thm_Auto_aux_gaussianDifference_mem
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (ξ : ℝ) :
    aux_fourierPlane (hMultiplier γ i j) (ξ, -ξ) = 0 := by
  change aux_fourierPlane (fun v : RealPlane =>
    sMultiplier γ i j v.1 * sMultiplier γ i j v.2 - gaussianDifference γ i j v) (ξ, -ξ) = 0
  rw [aux_fourierPlane_sub]
  · rw [aux_sMultiplier_tensor_fourier_diagonal,
      aux_gaussianDifference_fourier_diagonal,
      aux_gammaGaussian_fourier_diagonal,
      aux_gammaGaussian_fourier_diagonal]
    by_cases h : γ.orientation i = 0
    · simp only [dif_pos h]
      ring
    · simp only [dif_neg h]
      ring
  · exact Auto.aux_memW0_integrable_of_addHaar
      ((sMultiplier_memW0 γ i j).aux_mul_prod (sMultiplier_memW0 γ i j))
  · exact Auto.aux_memW0_integrable_of_addHaar
      (aux_gaussianDifference_mem γ i j)
end Auto
