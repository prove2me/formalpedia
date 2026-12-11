-- Prove2me | Theorems.hex_3f.hex_9c.Thm_Conway99Terwilliger_solve_3a_4b
-- name    : Conway99Terwilliger.solve_3a_4b
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:13:21.981294+00:00
-- url     : https://prove2.me/theorems/3f9cc7c7-ac3c-5087-8ee3-296b09b87bc2
-- title:
--   Solve 3a 4b (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.solve_3a_4b` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L20-L41

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.solve_3a_4b (a b s c x y : Nat)
    (hs : a + b = s)
    (heq : 3 * a + c = 4 * b)
    (hxy : x + y = s)
    (hx : 7 * x + c = 4 * s) :
    a = x ∧ b = y := by sorry
