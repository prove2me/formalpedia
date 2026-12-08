-- Prove2me | Theorems.hex_0f.hex_c2.Thm_Prove2MeErdosHajnalMixedOrdinalChromatic_mixed_orders
-- name    : Prove2MeErdosHajnalMixedOrdinalChromatic.mixed_orders
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:32:01.210595+00:00
-- url     : https://prove2.me/theorems/0fc2778c-6ccf-5592-8217-da04d7389a05
-- title:
--   Two successive cardinals and the exact mixed ordinal powers
-- statement:
--   For any infinite μ, let λ be its successor cardinal and κ the successor of λ. On any ordinal τ of cardinality κ, a witness of global chromatic number λ exists exactly if a cardinal-local witness on κ exists and τ=κ^d·λ^e as an ordinal for positive d and nonnegative e. [Original source](https://users.renyi.hu/~p_erdos/1969-13.pdf#page=3) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-hajnal-ordinal-square-chromatic/MIXED-ORDER-SPECTRUM.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-hajnal-ordinal-square-chromatic/MIXED-ORDER-REVIEW.md)
-- source:
--   Erdős–Hajnal, Erdős Problem 919, later conditional mixed-order classification, https://users.renyi.hu/~p_erdos/1969-13.pdf#page=3

import Definitions.hex_79.hex_9e.Def_Prove2MeErdosHajnalMixedOrdinalChromatic

open Prove2MeErdosHajnalMixedOrdinalChromatic

open scoped BigOperators

theorem Prove2MeErdosHajnalMixedOrdinalChromatic.mixed_orders (μ : Cardinal) (hμ : Cardinal.aleph0 ≤ μ) (τ : Ordinal)
    (hτ : τ.card=Order.succ (Order.succ μ)) :
    let lambdaCard := Order.succ μ
    let κ := Order.succ lambdaCard
    OrdinalWitness τ μ lambdaCard ↔ CardinalWitness κ μ lambdaCard ∧
      ∃ d e : ℕ, 1 ≤ d ∧ τ=(κ.ord)^d*(lambdaCard.ord)^e := by sorry
