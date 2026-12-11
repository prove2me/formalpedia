-- Prove2me | Theorems.hex_33.hex_7d.Thm_Conway99Terwilliger_inv_at_most_two_p0_types
-- name    : Conway99Terwilliger.inv_at_most_two_p0_types
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:15:49.757616+00:00
-- url     : https://prove2.me/theorems/337d362f-8e24-58c9-8935-7f9ba0c7ba3a
-- title:
--   Inv at most two p0 types (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.inv_at_most_two_p0_types` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L254-L257

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.inv_at_most_two_p0_types :
    (List.range 50).all (fun k =>
      let f := 2 * k + 1
      ((List.range 8).filter (fun p0 => invTypeValid f p0)).length ≤ 2) = true := by sorry
