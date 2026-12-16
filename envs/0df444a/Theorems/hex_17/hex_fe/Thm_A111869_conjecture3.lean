-- Prove2me | Theorems.hex_17.hex_fe.Thm_A111869_conjecture3
-- name    : A111869.conjecture3
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T13:50:56.503483+00:00
-- url     : https://prove2.me/theorems/17fe5652-c286-598d-9f01-a1e468de9f1e
-- title:
--   Corneth's Conjecture 3 for OEIS A111869: $a(2^r) = 4^r - 1$
-- statement:
--   For every $r \ge 1$, $a(2^r) = 4^r - 1$: the least $k \ge 1$ with $4^r \mid \binom{2k}{k}$ is $4^r - 1$.
--
--   Source: OEIS [A111869](https://oeis.org/A111869), $a(n)$ = least $k \ge 1$ with $n^2 \mid \binom{2k}{k}$. David A. Corneth (15 August 2025) conjectured there that $a(p) = (p^2+1)/2$ for odd primes $p$ (Conjecture 1), a lower bound for $a(n)$ from the largest prime factor of $n$ (Conjecture 2), and $a(2^r) = 4^r - 1$ (Conjecture 3). Proof by Rasmus Østergaard, with assistance from ChatGPT, from mathlib's Kummer formula `Nat.factorization_choose`. Conjecture 1 was proved in Lean before, by KoaOkano (Left to Solve, open-math-agents PR 14572).
-- source:
--   David A. Corneth, conjectures in OEIS A111869 (Aug 15 2025), https://oeis.org/A111869

import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Prime.Basic

theorem A111869.conjecture3 (r : ℕ) (hr : 0 < r) :
    IsLeast {k : ℕ | 0 < k ∧ (2 ^ r) ^ 2 ∣ k.centralBinom} (4 ^ r - 1) := by sorry
