-- Prove2me | solution 3 for Auto.aux_caseThree.scratch_caseThreeB_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:15:29.572215+00:00
-- url     : https://prove2.me/submissions/c6959b76-d579-4309-a46d-b77924869d6d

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold scratch_caseThreeB.card; first | rfl | omega | ring | norm_num | simp_all | grind)
