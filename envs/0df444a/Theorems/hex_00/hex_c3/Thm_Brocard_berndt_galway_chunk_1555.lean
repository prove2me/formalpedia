-- Prove2me | Theorems.hex_00.hex_c3.Thm_Brocard_berndt_galway_chunk_1555
-- name    : Brocard.berndt_galway_chunk_1555
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-14T03:08:28.565005+00:00
-- url     : https://prove2.me/theorems/00c3bb63-f21d-4699-aee7-a06a5d5d2c5e
-- title:
--   No solutions of $n!+1=m^2$ with $279496402 \le n < 279676258$ (Berndt-Galway search, chunk 1555 of 5560)
-- statement:
--   Let $n$ and $m$ be natural numbers with
--   $$279496402 \le n < 279676258.$$
--   Then $n! + 1 \neq m^2$; that is, Brocard's equation has no solution with $n$ in this range.
--
--   Role: chunk 1555 of 5560 of the Berndt-Galway search range 8 <= n < 10^9 (chunk 443 of 556 of block 2, `Brocard.berndt_galway_block_2`; group g034); consecutive chunks meet end to end, and n < 8 is handled in the block 0 reduction.
--
--   **Method** For every such $n$ the proof exhibits a prime $p > n + 1$ for which $Q(Q-1)$ is a quadratic non-residue modulo $p$, where $Q = (-1)^{p-1-n}(p-1-n)!$; by Wilson's theorem $Q^2(n!+1) \equiv Q(Q-1) \pmod p$, so $n! + 1$ is not a square (the criterion of Berndt and Galway).
-- source:
--   B. C. Berndt and W. F. Galway, On the Brocard-Ramanujan Diophantine equation n! + 1 = m^2, Ramanujan J. 4 (2000), pp. 41-42, https://doi.org/10.1023/A:1009873805276 (the computer search for n < 10^9 with the quadratic non-residue criterion, proved here as `Brocard.berndt_galway_criterion`); finite verification of one sub-range of the block `Brocard.berndt_galway_block_2`.

import Mathlib.Data.Nat.Factorial.Basic

namespace Brocard

theorem berndt_galway_chunk_1555 (n m : ℕ) (h1 : 279496402 ≤ n) (h2 : n < 279676258) (h : Nat.factorial n + 1 = m ^ 2) : False := by sorry

end Brocard
