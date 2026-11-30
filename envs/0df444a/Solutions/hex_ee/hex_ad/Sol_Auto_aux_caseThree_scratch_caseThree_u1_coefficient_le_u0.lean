-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_u1_coefficient_le_u0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:34:40.985465+00:00
-- url     : https://prove2.me/submissions/16483ab0-fb53-410d-95bc-971fcb85e908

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
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution :
    2 * C_twoBumpEstimate 2 2 ≤
      9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 := by
  have htwo : 0 ≤ C_twoBumpEstimate 2 2 := by
    norm_num [C_twoBumpEstimate]
  have hscalar : (2 : ℝ) ≤ 9 * C_bumpTriangle 1 1 2 2 := by
    norm_num [C_bumpTriangle, C_bumpTriangleTilde, Real.rpow_natCast]
  calc
    2 * C_twoBumpEstimate 2 2 ≤
        (9 * C_bumpTriangle 1 1 2 2) * C_twoBumpEstimate 2 2 :=
      mul_le_mul_of_nonneg_right hscalar htwo
    _ = 9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 := by ring
end Auto.aux_caseThree
