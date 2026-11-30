-- Prove2me | Theorems.hex_2f.hex_85.Thm_Brocard_berndt_galway_group_071
-- name    : Brocard.berndt_galway_group_071
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-14T09:03:57.265849+00:00
-- url     : https://prove2.me/theorems/2f8574b2-3dbf-422c-84fe-7a816120063c
-- title:
--   No solutions of $n!+1=m^2$ with $583453237 \le n < 591726618$ (Berndt-Galway search, group 71 of 120)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$583453237 \le n < 591726618.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: group 71 of 120 of the Berndt-Galway search range 8 <= n < 10^9 (group 11 of 12 of block 5, `Brocard.berndt_galway_block_5`); it is proved from its 46 consecutive chunks (chunks 3245 to 3290 of 5560), and the groups meet end to end.
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_5`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_group_071 (n m : ℕ) (h1 : 583453237 ≤ n) (h2 : n < 591726618) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
