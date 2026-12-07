-- Prove2me | solution 2 for FairSelling.MixedGood.empty_bank
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:19.053129+00:00
-- url     : https://prove2.me/submissions/919dccc4-e299-41ee-a027-aa9f30e6f8cf

import Mathlib
import Definitions.hex_ee.hex_d2.Def_RequestProject_TPSSefxPhaseImp
import Definitions.hex_f5.hex_c7.Def_RequestProject_TPSSefxMixedExample
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.MixedGood
theorem solution : (PhaseTPS.emptyPStage (Fin 3) 2).bank = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
