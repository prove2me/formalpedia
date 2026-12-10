-- Prove2me | Theorems.hex_3f.hex_0c.Thm_ImmanantHermiteWronskian_thm18_staircase_tail_C1_exact
-- name    : ImmanantHermiteWronskian.thm18_staircase_tail_C1_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:30:43.794251+00:00
-- url     : https://prove2.me/theorems/3f0cfb6e-71f4-50ab-94b1-ca1867ff4d74
-- title:
--   Thm18 staircase tail C1 exact (ARR-2026-0XJ6EWWNAA8279GG)
-- statement:
--   Formalized theorem `ImmanantHermiteWronskian.thm18_staircase_tail_C1_exact` from **Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials** (`ARR-2026-0XJ6EWWNAA8279GG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L330-L344

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm18_staircase_tail_C1_exact (r v : Nat) :
    tailContentSum r v = -((v : Int) * (2 * (r : Int) + 2 * (v : Int) - 1)) := by sorry
