-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_fourScale_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:03.964135+00:00
-- url     : https://prove2.me/submissions/04b1b0c2-1edd-43f6-b608-6812d3c32e43

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution :
    0 ≤ C_fourScaleGaussianKernel 2 := by
  have hgauss : 0 ≤ max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate 2) :=
    (aux_C_gaussianBumpEstimate_nonneg 0).trans (le_max_left _ _)
  have hsecond : 0 ≤ max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate 2) :=
    (aux_C_secondGaussianEstimate_nonneg 0).trans (le_max_left _ _)
  unfold C_fourScaleGaussianKernel C_smoothDecay2
  exact add_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hgauss)
    (mul_nonneg (by positivity) hsecond)
end Auto.aux_caseThree
