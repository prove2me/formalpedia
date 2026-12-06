-- Prove2me | Theorems.hex_08.hex_38.Thm_PvsNP_bounded_positive_values_with_fixed_outside_factorizations
-- name    : PvsNP.bounded_positive_values_with_fixed_outside_factorizations
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:47:00.843592+00:00
-- url     : https://prove2.me/theorems/0838671f-0d4e-5c4d-b98c-6ad5e166acdf
-- title:
--   Bounded integers are counted by their free prime exponents and outside pattern
-- statement:
--   Choose a finite set P of prime indices and a finite family F of allowed factorization patterns outside P. Among the positive integers at most U, at most |F|(floor(log₂ U)+1)^|P| have their outside pattern in F. The count is zero when U=0.
--
--   This bound applies to multiplicative orbits whose prime factors outside a fixed set come from finitely many possible initial or reset patterns.
-- source:
--   Axis returns and exact affine rounds for two native marker heads, section Branches conjugate to finitely many multiplicative updates, recorded-diagonal-two-marker-affine-rounds.md.

import Mathlib

set_option autoImplicit false

theorem PvsNP.bounded_positive_values_with_fixed_outside_factorizations (primes : Finset ℕ) (patterns : Finset (ℕ →₀ ℕ)) (bound : ℕ) :
    ((Finset.Icc 1 bound).filter
      (fun value => value.factorization.filter (fun p => p ∉ primes) ∈ patterns)).card
      ≤ patterns.card * (bound.log2 + 1) ^ primes.card := by sorry
