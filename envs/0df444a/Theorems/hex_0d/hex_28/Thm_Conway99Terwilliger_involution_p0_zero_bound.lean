-- Prove2me | Theorems.hex_0d.hex_28.Thm_Conway99Terwilliger_involution_p0_zero_bound
-- name    : Conway99Terwilliger.involution_p0_zero_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:15:38.061206+00:00
-- url     : https://prove2.me/theorems/0d2841e7-9c03-5205-8ca9-9736eb2a73c8
-- title:
--   Involution p0 zero bound (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.involution_p0_zero_bound` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L212-L215

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.involution_p0_zero_bound (q f : Nat)
    (hf : f = 1 + 2 * q)
    (hq : 2 * q ≤ 7) :
    f ≤ 7 := by sorry
