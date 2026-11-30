-- Prove2me | Theorems.hex_2c.hex_3f.Thm_Kisage_theorem3_conservative_deletion
-- name    : Kisage.theorem3_conservative_deletion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:20:24.420507+00:00
-- url     : https://prove2.me/theorems/2c3fa1a2-bbfa-4322-b23c-371ae4e24ed6
-- title:
--   Kisage: theorem3 conservative deletion
-- statement:
--   **Theorem 3 (Conservative Deletion, ADR 0005 §3.1 #3)**:
--       An environment deletion `EnvOp.delete` is generated ONLY when:
--       1. `mode = .prune`,
--       2. the path is undeclared (`inp.declared = none`),
--       3. the virtual owner is self-owned (`(e.manager != inp.actor) = false`),
--       4. `e.origin = .created`,
--       5. `e.pending = none`,
--       6. the observation is a leaf matching `e.lastApplied`, and
--       7. `Delete + Own` permissions are granted.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L236-L327
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L236-L327

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.theorem3_conservative_deletion
    (inp : PathInput) (mode : Mode) (p : PathID) (v : Value)
    (hDel : (planPath inp mode).envOp = some (.delete p v)) :
    mode = .prune ∧
    inp.declared = none ∧
    PermSet.allows inp.granted permDeleteOwn = true ∧
    ∃ e actual,
      (planPath inp mode).recovery.virtualOwner = some e ∧
      (e.manager != inp.actor) = false ∧
      e.origin = .created ∧
      e.pending = none ∧
      inp.obs = .presentLeaf actual ∧
      (actual == e.lastApplied) = true ∧
      v = e.lastApplied := by sorry
