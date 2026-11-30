-- Prove2me | Theorems.hex_2f.hex_f4.Thm_Kisage_buildEnvOp_none_of_not_set_or_delete
-- name    : Kisage.buildEnvOp_none_of_not_set_or_delete
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:00:54.095449+00:00
-- url     : https://prove2.me/theorems/2ff43dad-2879-56eb-bcbb-5ff36740a2c1
-- title:
--   Kisage: build Env Op none of not set or delete
-- statement:
--   Helper lemma: when `act ≠ .setLeaf` and `act ≠ .deleteLeaf`, `buildEnvOp` is `none`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L48-L53
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L48-L53

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.buildEnvOp_none_of_not_set_or_delete
    (path : PathID) (dec : DecisionKind) (act : ActionKind)
    (declared : Option Value) (virtualOwner : Option OwnerEntry) (obs : Observed)
    (hNotSet : act ≠ .setLeaf) (hNotDel : act ≠ .deleteLeaf) :
    buildEnvOp path dec act declared virtualOwner obs = none := by sorry
