-- Prove2me | Theorems.hex_2e.hex_9c.Thm_Sublemma_OEIS_oeis_a127363
-- name    : Sublemma.OEIS.oeis_a127363
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:47.385485+00:00
-- url     : https://prove2.me/theorems/2e9c75de-0894-5ac9-98f2-34e079108de5
-- title:
--   A127363: a(n) = Sum_{k=0..n} C(n, floor(k/2)) * (-4)^(n-k)
-- statement:
--   # A127363: a(n) = Sum_{k=0..n} C(n, floor(k/2)) * (-4)^(n-k)
--
--   Source: https://oeis.org/A127363
--   Credit: @gaudinfrederic
--
--   Conjecture (R. J. Mathar, in the comments of A127363): the sequence satisfies
--   the linear recurrence
--
--     `4*n*a(n) + (17*n-8)*a(n-1) + 2*(-8*n-1)*a(n-2) + 68*(-n+2)*a(n-3) = 0`.
--
--   ## Encoding
--
--   * The sequence is integer-valued (`a 0 = 1`, `a 1 = -3`, `a 2 = 14`,
--     `a 3 = -57`, ...), so `a` is defined over `ℤ` and the sum runs over
--     `Finset.range (n + 1)` with `C(n, k/2)` read as `Nat.choose n (k / 2)`.
--   * The recurrence is stated for every `n ≥ 3`, the smallest range on which all
--     of `a (n - 1)`, `a (n - 2)`, `a (n - 3)` are defined (the source gives no
--     explicit range; `n ≥ 3` is the standard reading).
-- source:
--   https://oeis.org/A127363

import Mathlib
import Definitions.hex_2c.hex_82.Def_Sublemma_Rem_oeis_a127363

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a127363 : ∀ n : ℕ, 3 ≤ n →
    4 * n * a n + (17 * n - 8 : ℤ) * a (n - 1) + (2 * (-8 * n - 1) : ℤ) * a (n - 2) +
      (68 * (-n + 2 : ℤ)) * a (n - 3) = 0 := by sorry
end Sublemma.OEIS
