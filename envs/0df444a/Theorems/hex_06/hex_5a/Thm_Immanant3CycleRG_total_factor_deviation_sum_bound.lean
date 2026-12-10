-- Prove2me | Theorems.hex_06.hex_5a.Thm_Immanant3CycleRG_total_factor_deviation_sum_bound
-- name    : Immanant3CycleRG.total_factor_deviation_sum_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:55:08.098023+00:00
-- url     : https://prove2.me/theorems/065a256f-b74e-5d85-8093-0774d87334c7
-- title:
--   Total factor deviation sum bound: Theorem 23 (EXACT TOTAL DEVIATION SUM <= 4*w^2 / S FOR S >= 16*w^2)
-- statement:
--   Theorem 23 (EXACT TOTAL DEVIATION SUM <= 4*w^2 / S FOR S >= 16*w^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant3CycleRG.total_factor_deviation_sum_bound` from `src/Immanant3CycleRG.lean` (`ARR-2026-485BEJN7S29HAAW5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal Z_3-Symmetry Obstructions, and Quantitative Rouche Thresholds for Signed Immanant Match", AIRR.SCIENCE record ARR-2026-485BEJN7S29HAAW5, https://airr.science/papers/ARR-2026-485BEJN7S29HAAW5/ — src/Immanant3CycleRG.lean#L431-L464

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem Immanant3CycleRG.total_factor_deviation_sum_bound (w S : Int) (hw : 1 ≤ w) (hS : 16 * w * w ≤ S) :
    24 * w * w + 2 * w * (w - 1) * S + 4 * w * w ≤ 4 * w * w * S ∧
    2 * (4 * w * w) ≤ S := by sorry
