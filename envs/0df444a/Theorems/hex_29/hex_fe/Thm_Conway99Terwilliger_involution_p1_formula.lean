-- Prove2me | Theorems.hex_29.hex_fe.Thm_Conway99Terwilliger_involution_p1_formula
-- name    : Conway99Terwilliger.involution_p1_formula
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:15:32.313067+00:00
-- url     : https://prove2.me/theorems/29fe6f44-fcd1-5630-911c-7c08feae3e73
-- title:
--   Involution p1 formula: ! ## Section 6: Involution (p = 2) Exact Classification -> Unique f = 1
-- statement:
--   ! ## Section 6: Involution (p = 2) Exact Classification -> Unique f = 1
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Conway99Terwilliger.involution_p1_formula` from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L207-L210

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.involution_p1_formula (p0 p1 q f : Nat)
    (hk2 : p0 + p1 + 2 * q = 7)
    (hf  : f = 1 + 2 * p0 * p0 + 2 * q) :
    p1 + f = 8 + 2 * p0 * p0 - p0 := by sorry
