-- Prove2me | Theorems.hex_33.hex_ff.Thm_Immanant3CycleRG_component_excess_pos_of_other
-- name    : Immanant3CycleRG.component_excess_pos_of_other
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:54:19.690509+00:00
-- url     : https://prove2.me/theorems/33ff08e5-efa5-5717-bd8d-9d05eac50e6c
-- title:
--   Component excess pos of other: Theorem 13 (STRICT POSITIVE EXCESS OF ALL NON-{2,3}-CYCLE COMPONENTS)
-- statement:
--   Theorem 13 (STRICT POSITIVE EXCESS OF ALL NON-{2,3}-CYCLE COMPONENTS).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant3CycleRG.component_excess_pos_of_other` from `src/Immanant3CycleRG.lean` (`ARR-2026-485BEJN7S29HAAW5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal Z_3-Symmetry Obstructions, and Quantitative Rouche Thresholds for Signed Immanant Match", AIRR.SCIENCE record ARR-2026-485BEJN7S29HAAW5, https://airr.science/papers/ARR-2026-485BEJN7S29HAAW5/ — src/Immanant3CycleRG.lean#L236-L240

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem Immanant3CycleRG.component_excess_pos_of_other (V e : Int) (hV : 2 ≤ V) (he : V - 1 ≤ e)
    (hother : 4 ≤ V ∨ V ≤ e) :
    1 ≤ 3 * e - 2 * V := by sorry
