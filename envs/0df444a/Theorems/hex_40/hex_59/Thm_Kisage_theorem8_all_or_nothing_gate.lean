-- Prove2me | Theorems.hex_40.hex_59.Thm_Kisage_theorem8_all_or_nothing_gate
-- name    : Kisage.theorem8_all_or_nothing_gate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:01:43.151425+00:00
-- url     : https://prove2.me/theorems/40593e17-3790-5a37-a326-311c4d1bd585
-- title:
--   Kisage: theorem8 all or nothing gate
-- statement:
--   **Theorem 8a (Intra-Mode Blocker All-or-Nothing Gate, ADR 0005 §3.1 #8)**:
--       If any path in the batch has a blocking decision (`blocker` or `policyDenied`), or if
--       `unresolvedRecovery` or `quarantined` is true, `gateBatch` suppresses all `envChanges`,
--       `metadataCandidates`, and `ownershipUpdates`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L651-L657
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L651-L657

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.theorem8_all_or_nothing_gate
    (plans : List PathPlan) (unresolvedRecovery quarantined : Bool)
    (hBlock : (unresolvedRecovery || quarantined || plans.any (fun p => isBlockingDecision p.decision || p.recovery.unresolved)) = true) :
    let g := gateBatch plans unresolvedRecovery quarantined
    g.blocked = true ∧ g.envChanges = [] ∧ g.metadataCandidates = [] ∧ g.ownershipUpdates = [] := by sorry
