-- Prove2me | Theorems.hex_27.hex_61.Thm_QuditBH_walk_exponent_strict_d3
-- name    : QuditBH.walk_exponent_strict_d3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:57:24.902468+00:00
-- url     : https://prove2.me/theorems/27614d97-4b97-5ad5-b207-1dba3e174bc0
-- title:
--   Walk exponent strict d3: Universal algebraic lower bound for `d >= 3`:
-- statement:
--   Universal algebraic lower bound for `d >= 3`:
--       `4 * m(d) * (k(d) + 2) >= d^2 + 4d + 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.walk_exponent_strict_d3` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L389-L436

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.walk_exponent_strict_d3 (d : Nat) (hd : 3 <= d) :
    d * d + 4 * d + 3 <= 4 * walkM d * (walkK d + 2) := by sorry
