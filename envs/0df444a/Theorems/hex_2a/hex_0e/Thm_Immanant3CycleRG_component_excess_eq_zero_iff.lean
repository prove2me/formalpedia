-- Prove2me | Theorems.hex_2a.hex_0e.Thm_Immanant3CycleRG_component_excess_eq_zero_iff
-- name    : Immanant3CycleRG.component_excess_eq_zero_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:54:13.77036+00:00
-- url     : https://prove2.me/theorems/2a0eac01-111c-5478-a326-ff273dee06a1
-- title:
--   Component excess eq zero iff: Theorem 12 (ISOLATED 3-CYCLE CHARACTERIZATION): 3*e - 2*V = 0 <-> V = 3 ∧ e = 2
-- statement:
--   Theorem 12 (ISOLATED 3-CYCLE CHARACTERIZATION): 3*e - 2*V = 0 <-> V = 3 ∧ e = 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant3CycleRG.component_excess_eq_zero_iff` from `src/Immanant3CycleRG.lean` (`ARR-2026-485BEJN7S29HAAW5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal Z_3-Symmetry Obstructions, and Quantitative Rouche Thresholds for Signed Immanant Match", AIRR.SCIENCE record ARR-2026-485BEJN7S29HAAW5, https://airr.science/papers/ARR-2026-485BEJN7S29HAAW5/ — src/Immanant3CycleRG.lean#L229-L234

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem Immanant3CycleRG.component_excess_eq_zero_iff (V e : Int) (hV : 2 ≤ V) (he : V - 1 ≤ e) :
    (3 * e - 2 * V = 0) ↔ (V = 3 ∧ e = 2) := by sorry
