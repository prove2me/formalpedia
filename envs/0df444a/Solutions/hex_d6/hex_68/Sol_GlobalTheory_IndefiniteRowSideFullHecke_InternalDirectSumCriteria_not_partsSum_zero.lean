-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria.not_partsSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:07:05.4251+00:00
-- url     : https://prove2.me/submissions/45c4a8d7-00f0-4010-80c7-89f9feca0280

import Mathlib
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_32.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InternalDirectSumOfParts
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
open Formalism.BasicNotions
universe u v
namespace GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
theorem _root_.solution (R : Ranks) :
    ¬ PartsSum R (fun _ => ℂ) (fun _ (_ : Unit) => (⊥ : Submodule ℂ ℂ)) := by
  intro h
  have h1 := (h 1 le_rfl (by have := R.two_le_m; omega)).2
  simp at h1
end GlobalTheory.IndefiniteRowSideFullHecke.InternalDirectSumCriteria
