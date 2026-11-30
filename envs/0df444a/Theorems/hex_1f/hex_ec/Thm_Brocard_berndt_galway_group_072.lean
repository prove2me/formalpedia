-- Prove2me | Theorems.hex_1f.hex_ec.Thm_Brocard_berndt_galway_group_072
-- name    : Brocard.berndt_galway_group_072
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-14T09:09:32.340811+00:00
-- url     : https://prove2.me/theorems/1fec789f-c391-4ef5-9e4c-2e71537768ba
-- title:
--   No solutions of $n!+1=m^2$ with $591726618 \le n < 600000000$ (Berndt-Galway search, group 72 of 120)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$591726618 \le n < 600000000.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: group 72 of 120 of the Berndt-Galway search range 8 <= n < 10^9 (group 12 of 12 of block 5, `Brocard.berndt_galway_block_5`); it is proved from its 46 consecutive chunks (chunks 3291 to 3336 of 5560), and the groups meet end to end.
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_5`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_group_072 (n m : ℕ) (h1 : 591726618 ≤ n) (h2 : n < 600000000) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
