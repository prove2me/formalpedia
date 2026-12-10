-- Prove2me | Theorems.hex_0e.hex_86.Thm_Immanant3CycleRG_exact_psi3_table_r2_to_6
-- name    : Immanant3CycleRG.exact_psi3_table_r2_to_6
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:55:22.37425+00:00
-- url     : https://prove2.me/theorems/0e86fc58-3434-5160-bc15-b5d5326bca0b
-- title:
--   Exact psi3 table r2 to 6: Theorem 25 (EXACT LEADING COEFFICIENTS OF Psi_{delta_r}^{(3)}(xi) FOR r = 2..6)
-- statement:
--   Theorem 25 (EXACT LEADING COEFFICIENTS OF Psi_{delta_r}^{(3)}(xi) FOR r = 2..6).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant3CycleRG.exact_psi3_table_r2_to_6` from `src/Immanant3CycleRG.lean` (`ARR-2026-485BEJN7S29HAAW5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal Z_3-Symmetry Obstructions, and Quantitative Rouche Thresholds for Signed Immanant Match", AIRR.SCIENCE record ARR-2026-485BEJN7S29HAAW5, https://airr.science/papers/ARR-2026-485BEJN7S29HAAW5/ — src/Immanant3CycleRG.lean#L495-L502

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem Immanant3CycleRG.exact_psi3_table_r2_to_6 :
    (tri 2 = 3  ∧ 3 * 2 / 3 = 2   ∧ 2 * tri 2 - 4 = 2) ∧
    (tri 3 = 6  ∧ 6 * 5 / 3 = 10  ∧ 2 * tri 3 - 4 = 8) ∧
    (tri 4 = 10 ∧ 10 * 9 / 3 = 30 ∧ 2 * tri 4 - 4 = 16) ∧
    (tri 5 = 15 ∧ 15 * 14 / 3 = 70 ∧ 2 * tri 5 - 4 = 26) ∧
    (tri 6 = 21 ∧ 21 * 20 / 3 = 140 ∧ 2 * tri 6 - 4 = 38) := by sorry
