-- Prove2me | solution 1 for Kisage.buildEnvOp_not_authorized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:01:36.630067+00:00
-- url     : https://prove2.me/submissions/9bc7d193-6cdd-400b-a9b9-3acd8efc5527

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (path : PathID) (dec : DecisionKind) (act : ActionKind)
    (declared : Option Value) (virtualOwner : Option OwnerEntry) (obs : Observed)
    (hNotAuth : dec ≠ .authorized) :
    buildEnvOp path dec act declared virtualOwner obs = none := by
  cases dec <;> simp_all [buildEnvOp]
end Kisage
