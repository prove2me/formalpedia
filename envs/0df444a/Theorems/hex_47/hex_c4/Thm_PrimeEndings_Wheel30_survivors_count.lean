-- Prove2me | Theorems.hex_47.hex_c4.Thm_PrimeEndings_Wheel30_survivors_count
-- name    : PrimeEndings.Wheel30.survivors_count
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T09:52:05.985564+00:00
-- url     : https://prove2.me/theorems/47c40777-666f-5cea-9320-cb5541f8cd50
-- title:
--   Exactly 8 of every 30 consecutive numbers survive
-- statement:
--   For every natural number $m$, exactly $8m$ of the numbers $0, 1, \dots, 30m-1$ survive the wheel-30 sieve:
--
--   $$\#\{\,n < 30m : \operatorname{survives}(n)\,\} = 8m.$$
--
--   The survivors repeat with period $30$, and each block of $30$ contains the eight residues $1, 7, 11, 13, 17, 19, 23, 29$, matching the recurrence $a(n+8) = a(n) + 30$ of OEIS A007775.
--
--   **Formalization Note.** `survives` is `PrimeEndings.Wheel30.survives` from `Def_PrimeEndings_Wheel30`: last decimal digit $1,3,7$ or $9$ and not a multiple of $3$. `Nat.count p n` counts the $k < n$ with $p(k)$.
-- source:
--   OEIS A007775, Numbers not divisible by 2, 3 or 5 (density 4/15, a(n+8) = a(n) + 30): https://oeis.org/A007775 ; wheel-30 sieve of the prime-endings study, https://github.com/mfala22ss/prime-endings

import Definitions.hex_2e.hex_5a.Def_PrimeEndings_Wheel30
import Mathlib

open PrimeEndings.Wheel30

namespace PrimeEndings.Wheel30
theorem survivors_count (m : ℕ) : Nat.count survives (30 * m) = 8 * m := by sorry
end PrimeEndings.Wheel30
