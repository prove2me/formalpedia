-- Prove2me | Theorems.hex_15.hex_a2.Thm_signed_two_cnf_projected_count_with_ternary_join
-- name    : signed_two_cnf_projected_count_with_ternary_join
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:34:05.126613+00:00
-- url     : https://prove2.me/theorems/15a2b4e8-b5d4-5c32-af5d-95ea252a48ad
-- title:
--   Exact projected counting for signed 2-CNF on a supplied nice decomposition
-- statement:
--   Given a valid rooted nice decomposition of a signed 2-CNF, count the distinct assignments to designated projected variables that admit at least one satisfying assignment to the auxiliary variables. If there are B decomposition nodes and every bag has at most h variables, its counting tables have at most 3^h entries per bag and use at most B(6h+1)3^h integer arithmetic operations for the table updates. For n projected variables, all counting entries and intermediate arithmetic values, including the ternary join transforms, lie in [0,2^n] and fit in n+1 nonnegative bits. The decomposition is supplied, covers the variables, and has an empty root bag.
-- source:
--   Formalized research result, inventory entry P08-01.

import Definitions.hex_29.hex_0a.Def_B66P0801
open SignedTwoCNF
open scoped BigOperators
open scoped BigOperators
open TernaryJoin
open TernaryJoin
open TernaryJoin
open TernaryJoin
open TernaryJoin ProjectedHistogram
open ProjectedHistogram TernaryJoin
open TernaryJoin ProjectedHistogram
open scoped BigOperators
open TernaryJoin
open ProjectedHistogram TernaryJoin
open ProjectedHistogram TernaryJoin
open ProjectedHistogram TernaryJoin
open SignedTwoCNF SignedTwoCNF.Decomposition
open scoped BigOperators

theorem signed_two_cnf_projected_count_with_ternary_join {V : Type} [Fintype V] [DecidableEq V] (orig : V→Bool) (t : Decomposition V) (ok : valid t) (h : Nat) (width : bagWidth t≤h) : Fintype.card (BoundaryValues orig t × BoundaryUnits orig t)≤3^h ∧ arithmeticWork orig t≤nodeCount t*((6*h+1)*3^h) ∧ (∀ b : BoundaryValues orig t,∀ k : Finset (BoundaryUnits orig t), 0≤∑ s∈k, (evaluate orig t ok).entries b s ∧ (∑ s∈k, (evaluate orig t ok).entries b s)≤(2:ℤ)^projectionSize orig) ∧ (∀ (l r : Decomposition V) (v : valid (.join l r)) (b : BoundaryValues orig l), joinFits orig l r v b ((2:ℤ)^projectionSize orig)) ∧ (bag t=∅ → seen t=Finset.univ → ∀ b s,(evaluate orig t ok).entries b s=projectedCount orig t) := by sorry
