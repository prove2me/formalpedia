-- Prove2me | Theorems.hex_27.hex_7e.Thm_Prove2MeFixedPerimeter_unique_crossover
-- name    : Prove2MeFixedPerimeter.unique_crossover
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:56.716058+00:00
-- url     : https://prove2.me/theorems/277ee772-f392-56e5-8b96-ca847d89c0fa
-- title:
--   Unique linear-density threshold at every modulus at least three
-- statement:
--   For every integer k at least three there is exactly one real c strictly between 2 raised to −k−1 and 1/(4k) at which the comparison changes. For every fixed density x below c in that interval, FD exceeds FO eventually at the index floor(xn). Above c the strict inequality reverses eventually. [Original source](https://arxiv.org/abs/2609.12005v2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/mccrea-single-crossover/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/mccrea-single-crossover/REVIEW.md)
-- source:
--   Marcus McCrea, Fixed-Perimeter Franklin Statistics and an Eventual Inequality, Conjecture 9.2, https://arxiv.org/abs/2609.12005v2

import Definitions.hex_b1.hex_99.Def_Prove2MeFixedPerimeter

open Prove2MeFixedPerimeter

open scoped BigOperators

theorem Prove2MeFixedPerimeter.unique_crossover (k : ℕ) (hk : 3 ≤ k) :
    let a := 1 / (2 : ℝ)^(k+1)
    let b := 1 / (4 * (k : ℝ))
    ∃! c : ℝ, a < c ∧ c < b ∧
      (∀ x : ℝ, a < x → x < c → ∃ N : ℕ, ∀ n ≥ N,
        countO (Nat.floor (x*n)) k n < countD (Nat.floor (x*n)) k n) ∧
      (∀ x : ℝ, c < x → x < b → ∃ N : ℕ, ∀ n ≥ N,
        countD (Nat.floor (x*n)) k n < countO (Nat.floor (x*n)) k n) := by sorry
