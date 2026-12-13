-- Prove2me | Theorems.hex_03.hex_67.Thm_RamseyOddLinked_ramsey_odd_linked_double_star
-- name    : RamseyOddLinked.ramsey_odd_linked_double_star
-- status  : Open
-- author  : @LG
-- created : 2026-12-13T01:22:10.072063+00:00
-- url     : https://prove2.me/theorems/036702bc-7543-5cf8-87ab-0a0c133bdbd1
-- title:
--   Goal — Ramsey number of odd-linked double stars
-- statement:
--   Conjecture 2 (Karamchedu-Karamchedu-Klawe-Vindas-Melendez, Nov 2026): for n,m,p>=2 the Ramsey number of the odd-linked double star equals max{2n+2m+2p-1, n+m+3p+1}. The exact source target. The genuine open problem.
-- source:
--   https://lefttosolve.com/p/ramsey-number-odd-linked-double-stars ; https://github.com/lefttosolve2/open-math-agents/blob/main/statements/ramsey-number-odd-linked-double-stars.lean

import Mathlib
import Definitions.hex_25.hex_ee.Def_RamseyOddLinked_Defs

namespace RamseyOddLinked
theorem ramsey_odd_linked_double_star :
    ∀ n m p : ℕ, 2 ≤ n → 2 ≤ m → 2 ≤ p →
      IsLeast (ramseyOrders (oddLinkedDoubleStar n m p))
        (max (2 * n + 2 * m + 2 * p - 1) (n + m + 3 * p + 1)) := by sorry
end RamseyOddLinked
