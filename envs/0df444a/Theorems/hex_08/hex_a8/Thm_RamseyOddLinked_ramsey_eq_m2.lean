-- Prove2me | Theorems.hex_08.hex_a8.Thm_RamseyOddLinked_ramsey_eq_m2
-- name    : RamseyOddLinked.ramsey_eq_m2
-- status  : Open
-- author  : @LG
-- created : 2026-12-13T01:21:48.418017+00:00
-- url     : https://prove2.me/theorems/08a8dd8b-81bd-57e4-8985-ae8ecce94455
-- title:
--   Karamchedu-Klawe 2022 — equality for m=2, n <= p-2
-- statement:
--   Karamchedu-Klawe (2022): equality holds when m=2 and n<=p-2. A proved literature partial result (another regime of the conjecture).
-- source:
--   https://lefttosolve.com/p/ramsey-number-odd-linked-double-stars ; https://github.com/lefttosolve2/open-math-agents/blob/main/statements/ramsey-number-odd-linked-double-stars.lean

import Mathlib
import Definitions.hex_25.hex_ee.Def_RamseyOddLinked_Defs

namespace RamseyOddLinked
theorem ramsey_eq_m2 :
    ∀ n p : ℕ, 2 ≤ n → 2 ≤ p → n ≤ p - 2 →
      IsLeast (ramseyOrders (oddLinkedDoubleStar n 2 p))
        (max (2 * n + 2 * 2 + 2 * p - 1) (n + 2 + 3 * p + 1)) := by sorry
end RamseyOddLinked
