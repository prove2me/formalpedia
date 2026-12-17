-- Prove2me | Theorems.hex_2e.hex_62.Thm_Sublemma_OEIS_oeis_a383245
-- name    : Sublemma.OEIS.oeis_a383245
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:51.369736+00:00
-- url     : https://prove2.me/theorems/2e623d0a-a66d-5f70-9200-15f3d3192273
-- title:
--   OEIS A383245
-- statement:
--   # OEIS A383245
--
--   Name: Nonnegative integers that contain the digit 0, or an even digit d immediately followed by
--   a digit >= d.
--
--   Conjecture (Paolo Xausa, in the entry): these are the numbers missing from A342043.
--
--   Sources: https://oeis.org/A383245 and https://oeis.org/A342043.
--
--   A342043 (When a digit d is even, the next digit is < d) is always extended with the smallest
--   positive integer not yet present that does not lead to a contradiction. Its greedy
--   construction is formalized exactly as in the accepted statement of oeis-a383246 (same
--   definitions `digitStep`, `admissible`, `firstDigit`, `lastDigit`, `follows`, `next`, `state`,
--   `a`): a candidate must be admissible (positive, no digit zero, every even digit of its own
--   decimal representation followed by a smaller digit), unused, and its first digit must respect
--   the rule after the last digit of the previous term. The seed previous term one imposes no
--   initial restriction; the zero-based function `a` represents source term n+1.
--
--   `inEntry m` is the defining property of A383245: the decimal representation of `m` contains
--   the digit 0, or contains two adjacent digits `d, e` (a contiguous sublist `[d, e]` of the
--   digits most significant first, `(Nat.digits 10 m).reverse`) with `d` even and `e >= d`. Since
--   `Nat.digits 10 0` is the empty list while the decimal representation of zero is the single
--   digit 0, the case `m = 0` is listed explicitly (zero is the first term of A383245).
--
--   The statement: the numbers missing from A342043 (natural numbers that are not a value of `a`)
--   are exactly the numbers of A383245.
-- source:
--   https://oeis.org/A383245

import Mathlib
import Definitions.hex_23.hex_b3.Def_Sublemma_Rem_oeis_a383245

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a383245 : ∀ m : ℕ, (¬ ∃ n : ℕ, a n = m) ↔ inEntry m := by sorry
end Sublemma.OEIS
