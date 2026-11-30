-- Prove2me | Theorems.hex_29.hex_6f.Thm_Brocard_berndt_galway_group_032
-- name    : Brocard.berndt_galway_group_032
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-14T02:43:51.68568+00:00
-- url     : https://prove2.me/theorems/296f9e9e-1622-4e97-aee5-7e6b3798b2cc
-- title:
--   No solutions of $n!+1=m^2$ with $258633093 \le n < 266906474$ (Berndt-Galway search, group 32 of 120)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$258633093 \le n < 266906474.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: group 32 of 120 of the Berndt-Galway search range 8 <= n < 10^9 (group 8 of 12 of block 2, `Brocard.berndt_galway_block_2`); it is proved from its 46 consecutive chunks (chunks 1439 to 1484 of 5560), and the groups meet end to end.
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_2`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_group_032 (n m : ℕ) (h1 : 258633093 ≤ n) (h2 : n < 266906474) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
