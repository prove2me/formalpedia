-- Prove2me | Theorems.hex_43.hex_8c.Thm_GRH_exact_prime_dilation_cancellation_in_centered_balanced_factors
-- name    : GRH.exact_prime_dilation_cancellation_in_centered_balanced_factors
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T17:46:32.908316+00:00
-- url     : https://prove2.me/theorems/438cdbc5-0d3a-4df0-ba65-4817577059ca
-- title:
--   Exact deletion of prime multiples with opposite Möbius weight
-- statement:
--   For a prime p congruent to 1 modulo q, the removed integers form disjoint pairs in the same residue class. Their signed sum is zero. Each of their total positive and absolute negative weights equals the sum of absolute coefficients over the bases. At every square cutoff the centered retained sum equals the original centered long sum. The cofinal conditions are equivalent.
-- source:
--   Formalized for the centered Möbius progression theorem and its balanced-factor estimate on Prove2Me. Finite signed cancellation and Mathlib’s theorem on primes in arithmetic progressions.

import Definitions.hex_57.hex_9a.Def_GRH_RoughMoebiusPairs
open Finset Filter GRH.BalancedMoebius GRH.RoughMoebiusPairs GRH.FactorialMoebius

theorem GRH.exact_prime_dilation_cancellation_in_centered_balanced_factors :
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (p V N : ℕ), p.Prime → (p:ZMod q)=1 →
      (∑ n ∈ removed p V N, term a V n)=0 ∧
      (∑ n ∈ removed p V N, max (term a V n) 0)=mass a p V N ∧
      (∑ n ∈ removed p V N, max (-term a V n) 0)=mass a p V N ∧
      removed p V N ⊆ Ioc 0 N) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (p u : ℕ), p.Prime → (p:ZMod q)=1 →
      centeredLong q a (u^2) u.sqrt u.sqrt = retained q a p u.sqrt (u^2)) ∧
    (cofinal ↔ cofinalRetained) := by sorry
