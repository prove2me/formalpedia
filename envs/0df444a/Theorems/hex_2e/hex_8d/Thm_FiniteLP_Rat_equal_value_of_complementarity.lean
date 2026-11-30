-- Prove2me | Theorems.hex_2e.hex_8d.Thm_FiniteLP_Rat_equal_value_of_complementarity
-- name    : FiniteLP.Rat.equal_value_of_complementarity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:42:30.373809+00:00
-- url     : https://prove2.me/theorems/2e8d3916-e7d5-4c30-a811-4126ea4a29f4
-- title:
--   Rat: equal value of complementarity
-- statement:
--   Vanishing slacks certify equality of values.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L104-L110
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L104-L110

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

theorem FiniteLP.Rat.equal_value_of_complementarity (p : PrimalFeasible A) (d : DualFeasible A g)
    (hcap : ∀ e, d.price e * (1 - ∑ i, A i e * p.weight i) = 0)
    (hdem : ∀ i, p.weight i * ((∑ e, A i e * d.price e) - g i) = 0) :
    primalValue g p = dualValue d := by sorry
