-- Prove2me | Theorems.hex_35.hex_56.Thm_Kisage_classifyPath_protected_not_env_action
-- name    : Kisage.classifyPath_protected_not_env_action
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:20:12.365746+00:00
-- url     : https://prove2.me/theorems/35563212-e322-4eeb-b03c-c37f5dcf69bc
-- title:
--   Kisage: classify Path protected not env action
-- statement:
--   Helper lemma: whenever `isProtectedStructure obs anc = true`, `selectModeAction (classifyPath ...)`
--       is neither `.setLeaf` nor `.deleteLeaf`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L170-L208
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L170-L208

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.classifyPath_protected_not_env_action
    (actor : ActorID) (declared : Option Value) (obs : Observed) (anc : AncestorStatus)
    (virtualOwner : Option OwnerEntry) (overlap : OverlapKind) (hasUnres : Bool)
    (hProt : isProtectedStructure obs anc = true) :
    let act := selectModeAction (classifyPath actor declared obs anc virtualOwner overlap hasUnres)
    act ≠ .setLeaf ∧ act ≠ .deleteLeaf := by sorry
