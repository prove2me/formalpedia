-- Prove2me | Theorems.hex_15.hex_e4.Thm_Brocard_berndt_galway_group_068
-- name    : Brocard.berndt_galway_group_068
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-14T08:38:43.456225+00:00
-- url     : https://prove2.me/theorems/15e49d65-9fa6-4776-806d-73805c1ad206
-- title:
--   No solutions of $n!+1=m^2$ with $558633093 \le n < 566906474$ (Berndt-Galway search, group 68 of 120)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$558633093 \le n < 566906474.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: group 68 of 120 of the Berndt-Galway search range 8 <= n < 10^9 (group 8 of 12 of block 5, `Brocard.berndt_galway_block_5`); it is proved from its 46 consecutive chunks (chunks 3107 to 3152 of 5560), and the groups meet end to end.
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_5`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_group_068 (n m : ℕ) (h1 : 558633093 ≤ n) (h2 : n < 566906474) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
