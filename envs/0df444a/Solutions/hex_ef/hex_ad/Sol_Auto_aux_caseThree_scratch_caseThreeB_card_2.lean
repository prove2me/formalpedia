-- Prove2me | solution 2 for Auto.aux_caseThree.scratch_caseThreeB_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:32.154577+00:00
-- url     : https://prove2.me/submissions/3dafdacb-618b-4517-8174-8726f09bfec8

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
theorem solution : scratch_caseThreeB.card = 36 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
