-- Prove2me | Theorems.hex_25.hex_59.Thm_Immanant3CycleRG_global_graph_excess_bound
-- name    : Immanant3CycleRG.global_graph_excess_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:54:26.224871+00:00
-- url     : https://prove2.me/theorems/25594db1-bc39-5614-8a95-1b7c2e1c73f7
-- title:
--   Global graph excess bound: Theorem 14 (GLOBAL TRANSPOSITION-GRAPH OPTIMALITY UNDER 2-WEIGHT CAP)
-- statement:
--   Theorem 14 (GLOBAL TRANSPOSITION-GRAPH OPTIMALITY UNDER 2-WEIGHT CAP).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant3CycleRG.global_graph_excess_bound` from `src/Immanant3CycleRG.lean` (`ARR-2026-485BEJN7S29HAAW5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal Z_3-Symmetry Obstructions, and Quantitative Rouche Thresholds for Signed Immanant Match", AIRR.SCIENCE record ARR-2026-485BEJN7S29HAAW5, https://airr.science/papers/ARR-2026-485BEJN7S29HAAW5/ — src/Immanant3CycleRG.lean#L242-L248

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem Immanant3CycleRG.global_graph_excess_bound (v n2 n_other : Int) (hcap : n2 ≤ v) (hoth : 0 ≤ n_other) :
    -v ≤ -n2 + n_other ∧ (-n2 + n_other = -v ↔ n2 = v ∧ n_other = 0) := by sorry
