-- Prove2me | Theorems.hex_33.hex_34.Thm_QuditBH_int_sq_nonneg
-- name    : QuditBH.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:56:38.856918+00:00
-- url     : https://prove2.me/theorems/3334f522-2cab-55e7-a57e-02c9f28cfc51
-- title:
--   Int sq nonneg: Every integer square is nonnegative
-- statement:
--   Every integer square is nonnegative.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.int_sq_nonneg` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L173-L180

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.int_sq_nonneg (a : Int) : 0 <= a * a := by sorry
