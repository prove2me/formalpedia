-- Prove2me | Theorems.hex_13.hex_cb.Thm_inverse_hilbert_diagonal_binomial_prime_window
-- name    : inverse_hilbert_diagonal_binomial_prime_window
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T10:13:23.429642+00:00
-- url     : https://prove2.me/theorems/13cba633-d5b9-5ddb-8964-5b8852e2c62e
-- title:
--   Exact product of primes in a window from a binomial coefficient and the inverse Hilbert diagonal
-- statement:
--   For all integers a ≥ 3 and 1 ≤ h ≤ a, divide binom(a+h,h) by its gcd with the lcm of the absolute diagonal entries of the inverse Hilbert matrix of order ceil(a/2). The quotient equals the product of the primes in (a,a+h], with the empty product equal to one.
-- source:
--   Ricardo Marangoni Brandão Bueno, Desenvolvimento RH, HILB-PHIP-002. https://app.notion.com/p/42a98395ac6e81928442f4a636f71bab

import Mathlib

theorem inverse_hilbert_diagonal_binomial_prime_window (a h : ℕ) (ha : 3≤a) (hh : 1≤h) (hw : h≤a) :
    let b := (a+1)/2
    let D := (Finset.range b).lcm (fun i =>
      (i+i+1)*(b+i).choose (b-1-i)*(b+i).choose (b-1-i)*((i+i).choose i)^2)
    (a+h).choose h / ((a+h).choose h).gcd D =
      ∏ p ∈ (Finset.Ioc a (a+h)).filter Nat.Prime,p := by sorry
