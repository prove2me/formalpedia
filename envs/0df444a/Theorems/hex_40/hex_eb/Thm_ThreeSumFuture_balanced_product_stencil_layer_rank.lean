-- Prove2me | Theorems.hex_40.hex_eb.Thm_ThreeSumFuture_balanced_product_stencil_layer_rank
-- name    : ThreeSumFuture.balanced_product_stencil_layer_rank
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:14:37.643942+00:00
-- url     : https://prove2.me/theorems/40eb045f-18a4-5ee5-8b38-f40625e24707
-- title:
--   Coefficient-stencil rank for balanced ternary products
-- statement:
--   Let Q be a finite set of ternary exponent vectors. A query q in Q extracts the coefficient at q from products of monomials whose operands have coordinate degrees at most two and total degrees floor(|q|/2) and ceil(|q|/2). The linear stencil and its evaluation points may be chosen separately for each q. Let R be any set of vectors of a fixed total degree, each coordinatewise below some q in Q. Then the union of the stencil supports has at least |R| distinct nodes.
-- source:
--   Original rank obstruction for the balanced homogeneous product regime of the ternary 3SUM frontier. Algorithmic context: Timothy M. Chan, https://arxiv.org/abs/2610.42012, Sections 2.1 and 3.1.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

open scoped BigOperators

set_option maxHeartbeats 1000000

theorem ThreeSumFuture.balanced_product_stencil_layer_rank {I E K : Type} [Fintype I] [DecidableEq I] [DecidableEq E] [Field K]
    (point : E → I → K) (queries below : Finset (I → ℕ))
    (stencil : (I → ℕ) → Finset E) (coeff : (I → ℕ) → E → K) (layer : ℕ)
    (hquery : ∀ q ∈ queries, ∀ i, q i ≤ 2)
    (hlayer : ∀ r ∈ below, (∑ i, r i) = layer)
    (hbelow : ∀ r ∈ below, ∃ q ∈ queries, ∀ i, r i ≤ q i)
    (hexact : ∀ q ∈ queries, ∀ a b : I → ℕ, (∀ i, a i ≤ 2) → (∀ i, b i ≤ 2) →
      (∑ i, a i) = (∑ i, q i) / 2 → (∑ i, b i) = ((∑ i, q i) + 1) / 2 →
      (∑ e ∈ stencil q, coeff q e * ∏ i, point e i ^ (a i + b i)) =
        if (fun i => a i + b i) = q then 1 else 0) :
    below.card ≤ (queries.biUnion stencil).card := by sorry
