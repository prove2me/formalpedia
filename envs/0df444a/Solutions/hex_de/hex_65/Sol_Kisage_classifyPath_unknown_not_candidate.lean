-- Prove2me | solution 1 for Kisage.classifyPath_unknown_not_candidate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:46:31.263164+00:00
-- url     : https://prove2.me/submissions/6efe4cb4-78d0-4b8a-bf65-75cc5a4973c0

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems

set_option autoImplicit true
open Kisage
namespace Kisage
theorem _root_.solution
    (actor : ActorID) (declared : Option Value) (obs : Observed) (anc : AncestorStatus)
    (virtualOwner : Option OwnerEntry) (overlap : OverlapKind) (hasUnres : Bool) (mode : Mode)
    (hUnk : isObservationUnknown obs anc = true) :
    selectModeKind (classifyPath actor declared obs anc virtualOwner overlap hasUnres) mode ≠ .candidate := by
  unfold classifyPath
  cases declared with
  | some _ =>
    cases overlap with
    | retiredCreatedOverlap | foreignConflict => cases mode <;> simp [selectModeKind]
    | retiredModifiedPendingRelease =>
      cases virtualOwner with
      | none =>
        by_cases hU : hasUnres = true <;> cases mode <;> simp [hU, selectModeKind]
      | some e =>
        by_cases hM : (e.manager != actor) = true
        · cases mode <;> simp [hM, selectModeKind]
        · by_cases hP : (e.pending.isSome || hasUnres) = true <;> cases mode <;> simp [hM, hP, selectModeKind]
    | none =>
      cases virtualOwner with
      | none => cases mode <;> simp [hUnk, selectModeKind]
      | some e =>
        by_cases hM : (e.manager != actor) = true
        · cases mode <;> simp [hM, selectModeKind]
        · by_cases hP : e.pending.isSome = true <;> cases mode <;> simp [hM, hP, hUnk, selectModeKind]
  | none =>
    cases virtualOwner with
    | none => cases mode <;> simp [selectModeKind]
    | some e =>
      by_cases hM : (e.manager != actor) = true
      · cases mode <;> simp [hM, selectModeKind]
      · by_cases hP : e.pending.isSome = true
        · cases mode <;> simp [hM, hP, selectModeKind]
        · cases hO : e.origin with
          | modified => cases mode <;> simp [hM, hP, hO, hUnk, selectModeKind]
          | created =>
            by_cases hOv : (overlap == .retiredCreatedOverlap) = true <;>
              cases mode <;> simp [hM, hP, hO, hOv, hUnk, selectModeKind]
end Kisage
