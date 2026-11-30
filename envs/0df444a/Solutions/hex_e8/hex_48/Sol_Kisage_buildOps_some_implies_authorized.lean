-- Prove2me | solution 1 for Kisage.buildOps_some_implies_authorized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:29:36.517844+00:00
-- url     : https://prove2.me/submissions/4af94159-ad03-41ee-bdff-1f08567aa036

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
    (hSome : (buildEnvOp path dec act declared virtualOwner obs).isSome = true ∨
             (buildMetadataCandidate path dec act declared virtualOwner obs).isSome = true ∨
             (buildOwnershipUpdate path actor dec act declared virtualOwner obs).isSome = true) :
    dec = .authorized := by
  cases dec <;> simp_all [buildEnvOp, buildMetadataCandidate, buildOwnershipUpdate]
end Kisage
