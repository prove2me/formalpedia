-- Prove2me | solution 1 for Auto.caseOneSlotIndex_encode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:40.922103+00:00
-- url     : https://prove2.me/submissions/5520c569-eca6-4a35-ae08-95e1577b56b4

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
namespace Auto
theorem _root_.solution (k : Fin 6) (r : Fin 5) :
    caseOneSlotIndex (k.1 * 5 + r.1) = (k, r) := by
  apply Prod.ext <;> apply Fin.ext <;> simp [caseOneSlotIndex]
  · omega
end Auto
