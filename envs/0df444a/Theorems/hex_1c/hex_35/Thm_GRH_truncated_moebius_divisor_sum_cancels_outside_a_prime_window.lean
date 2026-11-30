-- Prove2me | Theorems.hex_1c.hex_35.Thm_GRH_truncated_moebius_divisor_sum_cancels_outside_a_prime_window
-- name    : GRH.truncated_moebius_divisor_sum_cancels_outside_a_prime_window
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-27T16:46:16.254861+00:00
-- url     : https://prove2.me/theorems/1c352163-4481-5035-8643-eabd9726c3b7
-- title:
--   Exact cancellation in a truncated Möbius divisor sum at every prime factor
-- statement:
--   For any prime p dividing m, the sum of μ(e) over divisors e of m above V is minus the sum of μ(d) over divisors coprime to p with d≤V<pd. Its absolute value is at most the number of these crossing divisors. Replacing m by the product of its distinct prime factors preserves the coefficient for positive m. The coefficient vanishes when this product is at most V. For a positive power of p and V≥1 it is −1 when p exceeds V and zero otherwise.
-- source:
--   Formalized for the assigned centered Möbius progression theorem on Prove2Me. Elementary prime-divisor pairing and squarefree support of the Möbius function.

import Definitions.hex_4e.hex_4b.Def_GRH_BalancedMoebius
open Finset GRH.BalancedMoebius GRH.OneSidedMoebius GRH.FactorialMoebius

theorem GRH.truncated_moebius_divisor_sum_cancels_outside_a_prime_window :
    (∀ (p m V : ℕ), p.Prime → p ∣ m →
      tailDiv V m = primeWindow p V m ∧
      |tailDiv V m| ≤ ((m.divisors.filter (fun d => ¬p ∣ d ∧ d ≤ V ∧ V < p*d)).card:ℝ)) ∧
    (∀ (p a V : ℕ), p.Prime → 1 ≤ V → tailDiv V (p^(a+1)) = if V < p then -1 else 0) ∧
    (∀ (m V : ℕ), m≠0 → tailDiv V m=tailDiv V (rad m) ∧ (rad m≤V → tailDiv V m=0)) := by sorry
