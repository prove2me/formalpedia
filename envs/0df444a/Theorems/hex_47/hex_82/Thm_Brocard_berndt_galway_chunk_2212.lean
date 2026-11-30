-- Prove2me | Theorems.hex_47.hex_82.Thm_Brocard_berndt_galway_chunk_2212
-- name    : Brocard.berndt_galway_chunk_2212
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-14T05:44:43.031551+00:00
-- url     : https://prove2.me/theorems/4782b201-56b8-4968-859b-cb79a2ed9464
-- title:
--   No solutions of $n!+1=m^2$ with $397661870 \le n < 397841726$ (Berndt-Galway search, chunk 2212 of 5560)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$397661870 \le n < 397841726.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: chunk 2212 of 5560 of the Berndt-Galway search range 8 <= n < 10^9 (chunk 544 of 556 of block 3, `Brocard.berndt_galway_block_3`; group g048); consecutive chunks meet end to end, and n < 8 is handled in the block 0 reduction.
--
--   **Method** For every such $n$ the proof exhibits a prime $p > n + 1$ for which $Q(Q-1)$ is a quadratic non-residue modulo $p$, where $Q = (-1)^{p-1-n}(p-1-n)!$; by Wilson's theorem $Q^2(n!+1) \equiv Q(Q-1) \pmod p$, so $n! + 1$ is not a square (the criterion of Berndt and Galway).
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_3`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_chunk_2212 (n m : ℕ) (h1 : 397661870 ≤ n) (h2 : n < 397841726) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
