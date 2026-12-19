-- Prove2me | Theorems.hex_1d.hex_d9.Thm_primeGaps168_gap_of_two_hits
-- name    : primeGaps168_gap_of_two_hits
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:50:42.827486+00:00
-- url     : https://prove2.me/theorems/1dd98a67-54be-5d5d-87ed-45f227cc3384
-- title:
--   From two primes in Li’s tuple to consecutive prime gaps of at most $168$
-- statement:
--   Write $p_n$ for the primes in increasing order, starting at $p_0=2$. Let $H=\{0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168\}$. Suppose that for every natural threshold $B$, there is an integer $n\ge B$ and two shifts $a<b$ in $H$ such that $n+a$ and $n+b$ are prime. Then $\liminf_{n\to\infty}(p_{n+1}-p_n)\le 168$. Equivalently, infinitely many consecutive prime pairs have gap at most $168$.
-- source:
--   Xinrui Li, Prime gaps of at most 168 from a 37-dimensional sieve, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/paper/main.pdf, Equation (1) on p. 3 and the first paragraph on p. 4

import Mathlib
open Filter

theorem primeGaps168_gap_of_two_hits (h : ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧
      ∃ a ∈ ({0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,
        100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168} : Finset ℕ),
      ∃ b ∈ ({0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,
        100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168} : Finset ℕ),
      a < b ∧ Nat.Prime (n + a) ∧ Nat.Prime (n + b)) :
    liminf (fun n : ℕ =>
      (Nat.nth Nat.Prime (n + 1) : EReal) -
      (Nat.nth Nat.Prime n : EReal)) atTop ≤ 168 := by sorry
