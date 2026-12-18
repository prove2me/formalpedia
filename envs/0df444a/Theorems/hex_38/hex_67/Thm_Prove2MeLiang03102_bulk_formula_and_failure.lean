-- Prove2me | Theorems.hex_38.hex_67.Thm_Prove2MeLiang03102_bulk_formula_and_failure
-- name    : Prove2MeLiang03102.bulk_formula_and_failure
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:49:56.458421+00:00
-- url     : https://prove2.me/theorems/3867d4e0-c3fe-514f-9d9b-c9bedd451afa
-- title:
--   Exact bulk losing positions and arbitrarily late violations of period five
-- statement:
--   When the smaller variable heap m is at least 12, the position with fixed heap two and gap g loses precisely if g=2 and m is 0 or 1 modulo four, or if g≥3 and g is 2 modulo five. In particular every k≥3 gives a losing position at (4k+1,4k+3) and a winning position after adding five to both sizes. [Original source](https://arxiv.org/pdf/2611.29198v1#page=9) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/liang-slice-period/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/liang-slice-period/AUDIT.md)
-- source:
--   Kai Liang, Conjecture 4.3 and Definition 4.2, three-heap slice of game 0.3102, https://arxiv.org/pdf/2611.29198v1#page=9

import Definitions.hex_90.hex_b8.Def_Prove2MeLiang03102

open Prove2MeLiang03102

open scoped BigOperators

theorem Prove2MeLiang03102.bulk_formula_and_failure :
    (∀ m g : ℕ, 12 ≤ m →
      (¬ winning [2,m,m+g] ↔ (g=2 ∧ (m%4=0 ∨ m%4=1)) ∨ (3 ≤ g ∧ g%5=2))) ∧
    (∀ k : ℕ, 3 ≤ k → ¬ winning [2,4*k+1,4*k+3] ∧ winning [2,4*k+6,4*k+8]) := by sorry
