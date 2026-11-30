-- Prove2me | solution 1 for Kisage.buildOwnershipUpdate_not_authorized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:07:53.778329+00:00
-- url     : https://prove2.me/submissions/b9b22a42-19a6-4584-86c2-83f2fa61f106

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (path : PathID) (actor : ActorID) (dec : DecisionKind) (act : ActionKind)
    (declared : Option Value) (virtualOwner : Option OwnerEntry) (obs : Observed)
    (hNotAuth : dec ≠ .authorized) :
    buildOwnershipUpdate path actor dec act declared virtualOwner obs = none := by
  cases dec <;> simp_all [buildOwnershipUpdate]
end Kisage
