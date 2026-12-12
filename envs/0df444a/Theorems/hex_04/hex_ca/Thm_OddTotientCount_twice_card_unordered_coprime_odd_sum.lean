-- Prove2me | Theorems.hex_04.hex_ca.Thm_OddTotientCount_twice_card_unordered_coprime_odd_sum
-- name    : OddTotientCount.twice_card_unordered_coprime_odd_sum
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T19:08:26.072053+00:00
-- url     : https://prove2.me/theorems/04ca9d29-4a8d-5069-b658-b585ba9dabf2
-- title:
--   Unordered coprime pairs of bounded odd sum
-- statement:
--   For every nonnegative integer $H$, let $C(H)$ be the number of positive coprime pairs $(a,b)$ with $a<b$, odd sum, and $a+b\le H$. Then
--   $$
--   2C(H)=\sum_{\substack{3\le s\le H\\ s\text{ odd}}}\varphi(s).
--   $$
--   The strict ordering chooses one representative of each unordered pair.
-- source:
--   Elementary totient counting identity for odd sums, Lean handoff P37. Uses Mathlib's Nat.totient_eq_card_lt_and_coprime.

import Mathlib
open scoped BigOperators

theorem OddTotientCount.twice_card_unordered_coprime_odd_sum (H : ℕ) :
    2 * Nat.card {ab : ℕ × ℕ // 0 < ab.1 ∧ ab.1 < ab.2 ∧ ab.1.Coprime ab.2 ∧
      Odd (ab.1 + ab.2) ∧ ab.1 + ab.2 ≤ H} =
      ∑ s ∈ (Finset.Icc 3 H).filter Odd, s.totient := by sorry
