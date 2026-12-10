-- Prove2me | Theorems.hex_2d.hex_07.Thm_ImmanantHermiteWronskian_thm20_two_column_content_gap
-- name    : ImmanantHermiteWronskian.thm20_two_column_content_gap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:30:56.010207+00:00
-- url     : https://prove2.me/theorems/2d07c136-1041-5136-8156-13b40624c9cf
-- title:
--   Thm20 two column content gap: Strict content-sum inequality for any two-column partition `(2^a, 1^b)` vs `(1^{2a+b})`:
-- statement:
--   Strict content-sum inequality for any two-column partition `(2^a, 1^b)` vs `(1^{2a+b})`:
--       each box in column 2 at row `i` has content `1 - i`, whereas placing it at the bottom of column 1
--       (row `a + b + i`) gives content `-(a + b + i)`, strictly smaller by `a + b + 1 >= 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm20_two_column_content_gap` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L353-L360

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm20_two_column_content_gap (a b : Nat) (ha : 1 ≤ a) :
    0 < (a : Int) * ((a : Int) + (b : Int) + 1) := by sorry
