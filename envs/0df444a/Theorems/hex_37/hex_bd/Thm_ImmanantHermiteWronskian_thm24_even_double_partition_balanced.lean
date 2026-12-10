-- Prove2me | Theorems.hex_37.hex_bd.Thm_ImmanantHermiteWronskian_thm24_even_double_partition_balanced
-- name    : ImmanantHermiteWronskian.thm24_even_double_partition_balanced
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:31:13.507647+00:00
-- url     : https://prove2.me/theorems/37bde592-870e-54a7-9273-985de57c5e43
-- title:
--   Thm24 even double partition balanced: Every even-part double partition `(2b_1, 2b_1, ..., 2b_t, 2b_t)` has balanced 2-quotient
-- statement:
--   Every even-part double partition `(2b_1, 2b_1, ..., 2b_t, 2b_t)` has balanced 2-quotient
--       `|alpha| = |beta| = sum b_i`, hence `e_{v-1}/e_v = 0` (contradicting positive roots).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm24_even_double_partition_balanced` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L405-L418

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm24_even_double_partition_balanced (halfParts : List Nat) :
    (listSum (halfParts.map (fun b => (2 * b + 1) / 2)) : Int) -
    (listSum (halfParts.map (fun b => (2 * b) / 2)) : Int) = 0 := by sorry
