-- Prove2me | Theorems.hex_1d.hex_7d.Thm_FiniteLP_Rat_complementarity_of_equal_value
-- name    : FiniteLP.Rat.complementarity_of_equal_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:53:06.951585+00:00
-- url     : https://prove2.me/theorems/1d7d3cd6-69c9-4bb4-82d6-8a07209fd7b7
-- title:
--   Rat: complementarity of equal value
-- statement:
--   Equality of values forces every slack product to vanish.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L113-L129
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L113-L129

module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Set
public import Definitions.hex_26.hex_4c.Def_ErdosPaperI_RationalLP
set_option autoImplicit true
@[expose] public section
public section
open Finset
open FiniteLP FiniteLP.Rat
variable {I E : Type*} [Fintype I] [Fintype E]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : I → E → K} {g : I → K}

theorem FiniteLP.Rat.complementarity_of_equal_value (p : PrimalFeasible A) (d : DualFeasible A g)
    (heq : primalValue g p = dualValue d) :
    (∀ e, d.price e * (1 - ∑ i, A i e * p.weight i) = 0) ∧
    (∀ i, p.weight i * ((∑ e, A i e * d.price e) - g i) = 0) := by sorry
