-- Prove2me | Theorems.hex_0b.hex_24.Thm_Sublemma_OEIS_oeis_a101265
-- name    : Sublemma.OEIS.oeis_a101265
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:31.223868+00:00
-- url     : https://prove2.me/theorems/0b24442f-b336-50ba-b184-0d8639bb73ff
-- title:
--   A101265 and A032908: all positive solutions of (a+b)*(a+b+1) == 0 (mod a*b)
-- statement:
--   # A101265 and A032908: all positive solutions of (a+b)*(a+b+1) == 0 (mod a*b)
--   Sources: https://oeis.org/A101265 and https://oeis.org/A032908
--   Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
--
--   The entry A101265 records (Robert Israel, Aug 26 2015):
--
--     Conjecture: consecutive terms of this sequence and consecutive terms of A032908 provide
--     all the positive integer solutions of (a+b)*(a+b+1) == 0 (mod (a*b)).
--
--   A032908 carries the same comment with the two sequences exchanged. A later comment in both
--   entries (Sep 06 2015) says the conjecture is true and points to a Mathematics Stack Exchange
--   thread; no formal proof is recorded.
--
--   Reading of the source:
--   * `A101265` has offset 1 and is defined by its name: a(1) = 1, a(2) = 2, a(3) = 6 and
--     a(n) = 5*a(n-1) - 5*a(n-2) + a(n-3) for n > 3. The value given here at index 0 is not a term
--     of the sequence and is never used: `main` only uses indices n >= 1.
--   * `A032908` has offset 0 and data 2, 2, 3, 6, 14, 35, ...; its name is descriptive, so it is
--     defined by the recurrence in its formula section, a(n) = 4*a(n-1) - 4*a(n-2) + a(n-3), with the
--     first three terms of the data.
--   * A solution is a pair of positive integers; the condition is symmetric in a and b, so a pair of
--     consecutive terms may occur in either order.
--   * The pair a = b = 1 is a solution (2*3 is divisible by 1), but (1, 1) is not a pair of
--     consecutive terms of A101265 as indexed from 1, nor of A032908. It is the pair (a(0), a(1)) of
--     A101879, which is A101265 with one more leading 1, and it is the starting pair of the formula
--     a(n+1) = a(n)*(a(n)+1)/a(n-1) with a(0) = 1, a(1) = 1 given in A101265. `main` lists this pair
--     explicitly. Read without it, the conjecture fails at (1, 1) and nowhere else; the pair (2, 2)
--     is the pair (a(0), a(1)) of A032908 and needs no separate mention.
-- source:
--   https://oeis.org/A101265

import Mathlib
import Definitions.hex_07.hex_0e.Def_Sublemma_Rem_oeis_a101265

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a101265 : ∀ a b : ℤ, 0 < a → 0 < b →
    (a * b ∣ (a + b) * (a + b + 1) ↔
      (a = 1 ∧ b = 1) ∨
      (∃ n : ℕ, 1 ≤ n ∧
        ((a = A101265 n ∧ b = A101265 (n + 1)) ∨ (a = A101265 (n + 1) ∧ b = A101265 n))) ∨
      (∃ n : ℕ,
        (a = A032908 n ∧ b = A032908 (n + 1)) ∨ (a = A032908 (n + 1) ∧ b = A032908 n))) := by sorry
end Sublemma.OEIS
