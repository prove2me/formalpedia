-- Prove2me | Theorems.hex_0f.hex_40.Thm_Sublemma_OEIS_oeis_a263326
-- name    : Sublemma.OEIS.oeis_a263326
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:55:45.434456+00:00
-- url     : https://prove2.me/theorems/0f404f38-e765-5087-b72a-d9638bc2c7cd
-- title:
--   A263326 and a collision of shifted divisor sums
-- statement:
--   For fixed positive integers $k,s$, must the fractional parts of $\sum_{d\mid n}(d+k)^{-s}$ be nonzero and pairwise distinct for positive integers $n$?
-- source:
--   https://oeis.org/A263326

import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum
import Definitions.hex_38.hex_22.Def_Sublemma_Defs_oeis_a263326

set_option autoImplicit false

open Sublemma.Defs.oeis_a263326
open Problem

namespace Sublemma.OEIS
theorem oeis_a263326 : ∀ k s : ℕ, 0 < k → 0 < s →
    Set.InjOn (fun n : ℕ => Int.fract (shiftedDivisorSum k s n)) (Set.Ioi 0) ∧
    ∀ n : ℕ, 0 < n → Int.fract (shiftedDivisorSum k s n) ≠ 0 := by sorry
end Sublemma.OEIS
