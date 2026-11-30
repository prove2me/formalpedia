-- Prove2me | Theorems.hex_27.hex_91.Thm_Kisage_theorem10_cross_mode_anomaly_isolation
-- name    : Kisage.theorem10_cross_mode_anomaly_isolation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:48:34.95019+00:00
-- url     : https://prove2.me/theorems/279192e6-943a-5bef-8ef7-b55670025193
-- title:
--   Kisage: theorem10 cross mode anomaly isolation
-- statement:
--   **Theorem 10 (Cross-Mode Anomaly Isolation & Global Blocker Exceptions, ADR 0005 §3.1 #10)**:
--       1. Independent retired `Created` anomalies and prunable leaves are `.deferred` in `Apply` and `.blocker`/`.candidate` in `Prune`.
--       2. Independent declared conflicts and retired `Modified` unknowns are `.blocker` in `Apply` and `.deferred` in `Prune`.
--       3. `migrationRequired` and `unresolvedPending` are `.blocker` in both `Apply` and `Prune`.
--
--   Source: https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L764-L777
-- source:
--   https://github.com/Kaikei-e/kisage/blob/1158896a863898aa893b470e1a54ee82282d2861/Kisage/Theorems.lean#L764-L777

import Definitions.hex_a5.hex_82.Def_Kisage_Model
import Definitions.hex_8d.hex_b9.Def_Kisage_Recover
import Definitions.hex_d2.hex_6d.Def_Kisage_Plan
import Definitions.hex_27.hex_49.Def_Kisage_Theorems
set_option autoImplicit true
open Kisage

theorem Kisage.theorem10_cross_mode_anomaly_isolation :
    (selectMode .retiredCreatedAnomaly .apply).1 = .deferred ∧
    (selectMode .retiredCreatedAnomaly .prune).1 = .blocker ∧
    (selectMode .retiredCreatedPrunable .apply).1 = .deferred ∧
    (selectMode .retiredCreatedPrunable .prune).1 = .candidate ∧
    (selectMode .declaredConflict .apply).1 = .blocker ∧
    (selectMode .declaredConflict .prune).1 = .deferred ∧
    (selectMode .retiredModifiedUnknown .apply).1 = .blocker ∧
    (selectMode .retiredModifiedUnknown .prune).1 = .deferred ∧
    (selectMode .migrationRequired .apply).1 = .blocker ∧
    (selectMode .migrationRequired .prune).1 = .blocker ∧
    (selectMode .unresolvedPending .apply).1 = .blocker ∧
    (selectMode .unresolvedPending .prune).1 = .blocker := by sorry
