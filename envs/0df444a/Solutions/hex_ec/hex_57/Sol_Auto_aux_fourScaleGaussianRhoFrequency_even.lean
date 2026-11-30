-- Prove2me | solution 1 for Auto.aux_fourScaleGaussianRhoFrequency_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:51:21.148126+00:00
-- url     : https://prove2.me/submissions/0a03e704-a415-41b0-9e95-5a92479843f7

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_c6.hex_60.Thm_Auto_aux_standardBump_fourier_even
public import Theorems.hex_99.hex_73.Thm_Auto_aux_gaussian_neg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (muMinus muPlus lambdaMinus lambdaPlus nu xi : ℝ) :
    fourScaleGaussianRhoFrequency
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        muMinus muPlus lambdaMinus lambdaPlus nu (-xi) =
      fourScaleGaussianRhoFrequency
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        muMinus muPlus lambdaMinus lambdaPlus nu xi := by
  unfold fourScaleGaussianRhoFrequency
  have hlamMinus : lambdaMinus * -xi = -(lambdaMinus * xi) := by ring
  have hlamPlus : lambdaPlus * -xi = -(lambdaPlus * xi) := by ring
  have hmuMinus : muMinus * -xi = -(muMinus * xi) := by ring
  have hmuPlus : muPlus * -xi = -(muPlus * xi) := by ring
  rw [hlamMinus, hlamPlus, hmuMinus, hmuPlus,
    aux_standardBump_fourier_even,
    aux_standardBump_fourier_even,
    aux_gaussian_neg,
    aux_gaussian_neg]
end Auto
