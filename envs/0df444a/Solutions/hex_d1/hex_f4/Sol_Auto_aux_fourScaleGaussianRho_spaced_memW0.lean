-- Prove2me | solution 1 for Auto.aux_fourScaleGaussianRho_spaced_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:15.109594+00:00
-- url     : https://prove2.me/submissions/730a0c20-9420-48be-a84d-816d7bf8bdc3

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_76.hex_44.Thm_Auto_aux_fourScaleGaussianRho_memW0

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (a : ℤ → ℝ) (ha : SpacedSequence a)
    (r : ℤ) (nu : ℝ) (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    MemW0 (fourScaleGaussianRho
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
      (a (r - 1)) (a r) (a (r - 1)) (a r) nu) := by
  apply aux_fourScaleGaussianRho_memW0
  · exact (ha (r - 1)).1
  · exact (ha r).1
  · exact (ha (r - 1)).1
  · exact (ha r).1
  · refine ⟨le_rfl, ?_, le_rfl⟩
    convert (ha (r - 1)).2 using 1; ring_nf
  · exact hnu
end Auto
