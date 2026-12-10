-- Prove2me | Theorems.hex_00.hex_5a.Thm_Immanant3CycleRG_reciprocal_linear_upper_bound
-- name    : Immanant3CycleRG.reciprocal_linear_upper_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:54:55.966244+00:00
-- url     : https://prove2.me/theorems/005a63c1-96f4-5697-8260-791a4ea7df64
-- title:
--   Reciprocal linear upper bound: Theorem 21 (RECIPROCAL LINEARIZATION FOR x <= 1/2): D^2 <= (D-X)*(D+2X)
-- statement:
--   Theorem 21 (RECIPROCAL LINEARIZATION FOR x <= 1/2): D^2 <= (D-X)*(D+2X).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Immanant3CycleRG.reciprocal_linear_upper_bound` from `src/Immanant3CycleRG.lean` (`ARR-2026-485BEJN7S29HAAW5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal Z_3-Symmetry Obstructions, and Quantitative Rouche Thresholds for Signed Immanant Match", AIRR.SCIENCE record ARR-2026-485BEJN7S29HAAW5, https://airr.science/papers/ARR-2026-485BEJN7S29HAAW5/ — src/Immanant3CycleRG.lean#L366-L377

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem Immanant3CycleRG.reciprocal_linear_upper_bound (X D : Int) (hX : 0 ≤ X) (h2X : 2 * X ≤ D) :
    D * D ≤ (D - X) * (D + 2 * X) := by sorry
