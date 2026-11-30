-- Prove2me | Theorems.hex_1f.hex_e2.Thm_Kisage_theorem1_scope_and_frame
-- name    : Kisage.theorem1_scope_and_frame
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:29:40.721114+00:00
-- url     : https://prove2.me/theorems/1fe27f73-49c6-4298-891c-bf0725503bc7
-- title:
--   Kisage: theorem1 scope and frame
-- statement:
--   **Theorem 1b (Normal Plan Scope & `M_A` Frame Bound, ADR 0005 §3.1 #1)**:
--       Whenever `planPath` emits an `envOp`, `metadataCandidate`, or `ownershipUpdate`,
--       its `decision` is `.authorized`, `PermSet.allows inp.granted (planPath inp mode).requiredPerms = true`,
--       and the path lies within `M_A(d, σ)` (`(planPath inp mode).inMA = true`).
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L119-L166
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L119-L166

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.theorem1_scope_and_frame
    (inp : PathInput) (mode : Mode)
    (hWork : (planPath inp mode).envOp.isSome = true ∨
             (planPath inp mode).metadataCandidate.isSome = true ∨
             (planPath inp mode).ownershipUpdate.isSome = true) :
    (planPath inp mode).decision = .authorized ∧
    PermSet.allows inp.granted (planPath inp mode).requiredPerms = true ∧
    (planPath inp mode).inMA = true := by sorry
