-- Prove2me | Theorems.hex_3e.hex_b2.Thm_DeletedPrimes_count_eq_sum
-- name    : DeletedPrimes.count_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T21:51:41.795847+00:00
-- url     : https://prove2.me/theorems/3eb2e5e7-aa59-4132-914d-58be18ba838c
-- title:
--   Deleted Primes: count eq sum
-- statement:
--   Legendre's identity, finite form: `N_S(x) = ∑_{d ≤ x} μ_S(d) ⌊x/d⌋`.
--
--   Source: https://github.com/BingoBaggins/deleted-primes/blob/8018e151c53b7ca4ffb0035ca3f455f1254bcdc8/DeletedPrimes/Legendre.lean#L155-L169
-- source:
--   https://github.com/BingoBaggins/deleted-primes/blob/8018e151c53b7ca4ffb0035ca3f455f1254bcdc8/DeletedPrimes/Legendre.lean#L155-L169

import Definitions.hex_01.hex_f7.Def_DeletedPrimes_Basic
import Definitions.hex_4e.hex_97.Def_DeletedPrimes_Legendre
set_option autoImplicit false
open Real Filter Topology
open DeletedPrimes
noncomputable section
open Classical
variable {S : Set ℕ}

theorem DeletedPrimes.count_eq_sum (hS : ∀ p ∈ S, p.Prime) (x : ℝ) :
    (count S x : ℝ) = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (muS S d : ℝ) * (⌊x / d⌋₊ : ℝ) := by sorry
