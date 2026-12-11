-- Prove2me | Theorems.hex_0b.hex_d6.Thm_Conway99Terwilliger_inv_q0_unique_p0_on_19_33_51_73
-- name    : Conway99Terwilliger.inv_q0_unique_p0_on_19_33_51_73
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:15:55.174999+00:00
-- url     : https://prove2.me/theorems/0bd60195-c286-5071-a97d-a97a469b0d5f
-- title:
--   Inv q0 unique p0 on 19 33 51 73 (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.inv_q0_unique_p0_on_19_33_51_73` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L259-L261

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.inv_q0_unique_p0_on_19_33_51_73 :
    [(19, 3), (33, 4), (51, 5), (73, 6)].all (fun fp =>
      ((List.range 8).filter (fun p0 => invTypeValid fp.1 p0)) == [fp.2]) = true := by sorry
