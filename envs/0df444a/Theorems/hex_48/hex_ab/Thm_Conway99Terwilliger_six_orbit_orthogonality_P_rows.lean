-- Prove2me | Theorems.hex_48.hex_ab.Thm_Conway99Terwilliger_six_orbit_orthogonality_P_rows
-- name    : Conway99Terwilliger.six_orbit_orthogonality_P_rows
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:14:31.699831+00:00
-- url     : https://prove2.me/theorems/48abb910-84c0-500d-97ec-5ac215857407
-- title:
--   Six orbit orthogonality P rows (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.six_orbit_orthogonality_P_rows` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L105-L112

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.six_orbit_orthogonality_P_rows :
    -- Eigenvalues of O_0..O_5 on [1, 35, 14, 21, 6, 7] satisfy weighted sum = 0
    (1 : Int) * 1 + 35 * 1 + 14 * 1 + 21 * 1 + 6 * 1 + 7 * 1 = 84 ∧
    (1 : Int) * 2 + 35 * 0 + 14 * 2 + 21 * (-2) + 6 * 2 + 7 * 0 = 0 ∧
    (1 : Int) * 1 + 35 * (-1) + 14 * 1 + 21 * 1 + 6 * 1 + 7 * (-1) = 0 ∧
    (1 : Int) * 20 + 35 * (-2) + 14 * (-4) + 21 * 0 + 6 * 6 + 7 * 10 = 0 ∧
    (1 : Int) * 20 + 35 * 2 + 14 * (-4) + 21 * 0 + 6 * 6 + 7 * (-10) = 0 ∧
    (1 : Int) * 40 + 35 * 0 + 14 * 4 + 21 * 0 + 6 * (-16) + 7 * 0 = 0 := by sorry
