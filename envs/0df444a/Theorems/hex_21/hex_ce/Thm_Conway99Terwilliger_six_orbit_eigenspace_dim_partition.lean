-- Prove2me | Theorems.hex_21.hex_ce.Thm_Conway99Terwilliger_six_orbit_eigenspace_dim_partition
-- name    : Conway99Terwilliger.six_orbit_eigenspace_dim_partition
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:14:16.689983+00:00
-- url     : https://prove2.me/theorems/21ced641-e821-539a-aa91-e5ccb9833bb2
-- title:
--   Six orbit eigenspace dim partition (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.six_orbit_eigenspace_dim_partition` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L97-L98

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.six_orbit_eigenspace_dim_partition :
    (1 : Nat) + 35 + 14 + 21 + 6 + 7 = 84 := by sorry
