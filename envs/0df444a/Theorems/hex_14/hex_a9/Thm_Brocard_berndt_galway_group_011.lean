-- Prove2me | Theorems.hex_14.hex_a9.Thm_Brocard_berndt_galway_group_011
-- name    : Brocard.berndt_galway_group_011
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-13T20:02:42.776112+00:00
-- url     : https://prove2.me/theorems/14a93c89-6d07-4e78-b08e-25c370edadf8
-- title:
--   No solutions of $n!+1=m^2$ with $83453238 \le n < 91726619$ (Berndt-Galway search, group 11 of 120)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$83453238 \le n < 91726619.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: group 11 of 120 of the Berndt-Galway search range 8 <= n < 10^9 (group 11 of 12 of block 0, `Brocard.berndt_galway_block_0`); it is proved from its 46 consecutive chunks (chunks 465 to 510 of 5560), and the groups meet end to end.
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_0`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_group_011 (n m : ℕ) (h1 : 83453238 ≤ n) (h2 : n < 91726619) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
