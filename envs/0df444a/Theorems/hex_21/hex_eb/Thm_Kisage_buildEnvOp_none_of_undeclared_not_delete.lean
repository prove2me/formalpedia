-- Prove2me | Theorems.hex_21.hex_eb.Thm_Kisage_buildEnvOp_none_of_undeclared_not_delete
-- name    : Kisage.buildEnvOp_none_of_undeclared_not_delete
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:00:58.946375+00:00
-- url     : https://prove2.me/theorems/21ebc045-c828-5eb9-bbd7-4ab0ba2b5a0d
-- title:
--   Kisage: build Env Op none of undeclared not delete
-- statement:
--   Helper lemma: when `declared = none` and `act ≠ .deleteLeaf`, `buildEnvOp` is `none`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L56-L61
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L56-L61

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.buildEnvOp_none_of_undeclared_not_delete
    (path : PathID) (dec : DecisionKind) (act : ActionKind)
    (virtualOwner : Option OwnerEntry) (obs : Observed)
    (hNotDel : act ≠ .deleteLeaf) :
    buildEnvOp path dec act none virtualOwner obs = none := by sorry
