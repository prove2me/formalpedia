-- Prove2me | Theorems.hex_32.hex_47.Thm_QuditBH_samuelson_zero_sum
-- name    : QuditBH.samuelson_zero_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:59:30.905643+00:00
-- url     : https://prove2.me/theorems/32470904-f0b9-51a1-b4f8-6772007cb568
-- title:
--   Samuelson zero sum: Universal discrete Samuelson inequality for zero-sum integer vectors `x :: xs`
-- statement:
--   Universal discrete Samuelson inequality for zero-sum integer vectors `x :: xs`
--       (length `K = xs.length + 1`):
--       if `x + sum xs = 0`, then `K * x^2 <= (K - 1) * (x^2 + sumSq xs)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.samuelson_zero_sum` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L247-L264

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.samuelson_zero_sum (x : Int) (xs : List Int) (hzero : x + listSum xs = 0) :
    ((xs.length : Int) + 1) * (x * x) <= (xs.length : Int) * (x * x + listSumSq xs) := by sorry
