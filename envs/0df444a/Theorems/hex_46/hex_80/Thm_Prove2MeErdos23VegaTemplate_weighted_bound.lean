-- Prove2me | Theorems.hex_46.hex_80.Thm_Prove2MeErdos23VegaTemplate_weighted_bound
-- name    : Prove2MeErdos23VegaTemplate.weighted_bound
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:27:55.389656+00:00
-- url     : https://prove2.me/theorems/468027f5-893a-5490-80bf-f733e0c9b317
-- title:
--   Weighted monochromatic-edge bound 1/25 of mass squared
-- statement:
--   For every finite simple graph with the ordered-core crown template, and any nonnegative weights, a bipartition leaves at most the square of the total vertex mass divided by 25 as monochromatic edge mass. [Original source](https://www.erdosproblems.com/23) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-23-vega/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-23-vega/REVIEW.md)
-- source:
--   Erdős Problem 23, Vega template and the ordered-core generalization, https://www.erdosproblems.com/23

import Definitions.hex_e7.hex_5e.Def_Prove2MeErdos23VegaTemplate

open Prove2MeErdos23VegaTemplate

open scoped BigOperators

theorem Prove2MeErdos23VegaTemplate.weighted_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : OrderedCrown G)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ c : V → Bool, badMass G w c ≤ (∑ v, w v)^2/25 := by sorry
