-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThreeSlotIndex_encode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:37.005769+00:00
-- url     : https://prove2.me/submissions/a0b18b3a-960d-4086-a251-56a07163a8a4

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
namespace Auto.aux_caseThree
theorem _root_.solution (k : Fin 6) (e : Fin 2) (r : Fin 3) :
    scratch_caseThreeSlotIndex ((k.1 * 2 + e.1) * 3 + r.1) = ((k, e), r) := by
  apply Prod.ext
  · apply Prod.ext
    · apply Fin.ext
      simp [scratch_caseThreeSlotIndex]
      omega
    · apply Fin.ext
      simp [scratch_caseThreeSlotIndex]
      omega
  · apply Fin.ext
    simp [scratch_caseThreeSlotIndex]
end Auto.aux_caseThree
