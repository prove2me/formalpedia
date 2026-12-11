-- Prove2me | Theorems.hex_39.hex_39.Thm_Conway99Terwilliger_pk_scaled_120_row_sum_and_norm
-- name    : Conway99Terwilliger.pk_scaled_120_row_sum_and_norm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:14:23.36788+00:00
-- url     : https://prove2.me/theorems/3939f127-7822-5319-af33-302f9c4435e9
-- title:
--   Pk scaled 120 row sum and norm (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.pk_scaled_120_row_sum_and_norm` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L100-L103

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.pk_scaled_120_row_sum_and_norm :
    (100 : Int) - 10 * 2 + 0 * 1 - 9 * 20 + 1 * 20 + 2 * 40 = 0 ∧
    84 * ((100 : Int)^2 + 2 * (-10)^2 + 1 * 0^2 + 20 * (-9)^2 + 20 * 1^2 + 40 * 2^2) = 70 * 120^2 ∧
    84 * (100 : Nat) = 70 * 120 := by sorry
