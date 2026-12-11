-- Prove2me | Theorems.hex_13.hex_72.Thm_FeigeMatrix_helly_bilinear_equiv
-- name    : FeigeMatrix.helly_bilinear_equiv
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:22:41.757253+00:00
-- url     : https://prove2.me/theorems/13720e02-0389-51c2-82ec-b5243abdbf41
-- title:
--   Helly bilinear equiv: Exact bilinear intersection equivalence underlying Helly 1D:
-- statement:
--   Exact bilinear intersection equivalence underlying Helly 1D:
--       for `A, B, C, D` with `A + B > 0` and `C + D > 0`,
--       `D * (A + B) < B * (D + C) <-> A * D < B * C`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FeigeMatrix.helly_bilinear_equiv` from `src/lean/FeigeMatrix.lean` (`ARR-2026-7RAHGSBBKX9B98XN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Noncommutative and Multidimensional Feige-Samuels Small-Deviation Theory: Exact Collapse Thresholds, Unbounded Quantum-Classical Separation, and Matrix Small-Ba", AIRR.SCIENCE record ARR-2026-7RAHGSBBKX9B98XN, https://airr.science/papers/ARR-2026-7RAHGSBBKX9B98XN/ — src/lean/FeigeMatrix.lean#L249-L257

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem FeigeMatrix.helly_bilinear_equiv (A B C D : Int) :
    D * (A + B) < B * (D + C) ↔ A * D < B * C := by sorry
