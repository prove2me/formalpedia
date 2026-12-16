-- Prove2me | Theorems.hex_03.hex_96.Thm_A111869_conjecture2
-- name    : A111869.conjecture2
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T13:50:57.059995+00:00
-- url     : https://prove2.me/theorems/03963a2c-8468-5f72-91a5-5d3c93e24efa
-- title:
--   Prime-power lower bound for OEIS A111869 (Corneth's Conjecture 2)
-- statement:
--   If $p$ is a prime, $p^r \mid n$ with $n \ge 1$, and $k \ge 1$ has $n^2 \mid \binom{2k}{k}$, then $k \ge (p^{2r}-1)/2 + 1$. Hence $a(n) \ge (p^{2r}-1)/2 + 1$ for every prime power $p^r$ dividing $n$; with $p$ the largest prime factor of $n$ and $r = 1$ this is the bound $a(n) \ge (p^2+1)/2$.
--
--   Source: OEIS [A111869](https://oeis.org/A111869), $a(n)$ = least $k \ge 1$ with $n^2 \mid \binom{2k}{k}$. David A. Corneth (15 August 2025) conjectured there that $a(p) = (p^2+1)/2$ for odd primes $p$ (Conjecture 1), a lower bound for $a(n)$ from the largest prime factor of $n$ (Conjecture 2), and $a(2^r) = 4^r - 1$ (Conjecture 3). Proof by Rasmus Østergaard, with assistance from ChatGPT, from mathlib's Kummer formula `Nat.factorization_choose`. Conjecture 1 was proved in Lean before, by KoaOkano (Left to Solve, open-math-agents PR 14572).
-- source:
--   David A. Corneth, conjectures in OEIS A111869 (Aug 15 2025), https://oeis.org/A111869

import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Prime.Basic

theorem A111869.conjecture2 (n p r k : ℕ) (hn : 0 < n) (hp : p.Prime) (hd : p ^ r ∣ n) (hk : 0 < k)
    (h : n ^ 2 ∣ k.centralBinom) :
    (p ^ (2 * r) - 1) / 2 + 1 ≤ k := by sorry
