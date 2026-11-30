-- Prove2me | Theorems.hex_22.hex_a1.Thm_FiniteLP_Rat_weak_duality
-- name    : FiniteLP.Rat.weak_duality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:42:27.099999+00:00
-- url     : https://prove2.me/theorems/22a1bd8a-d91a-457f-a5b7-a5b21ff415e2
-- title:
--   Rat: weak duality
-- statement:
--   **Weak duality.**
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L96-L101
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L96-L101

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

theorem FiniteLP.Rat.weak_duality (p : PrimalFeasible A) (d : DualFeasible A g) :
    primalValue g p ≤ dualValue d := by sorry
