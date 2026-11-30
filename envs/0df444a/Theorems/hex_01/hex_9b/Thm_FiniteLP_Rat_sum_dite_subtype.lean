-- Prove2me | Theorems.hex_01.hex_9b.Thm_FiniteLP_Rat_sum_dite_subtype
-- name    : FiniteLP.Rat.sum_dite_subtype
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:28:11.973215+00:00
-- url     : https://prove2.me/theorems/019b9b2a-1072-4b48-967a-6f08bc55b78b
-- title:
--   Rat: sum dite subtype
-- statement:
--   Splitting a `dite`-weighted sum over a decidable predicate into a sum over
--   the corresponding subtype.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalFarkas.lean#L95-L108
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalFarkas.lean#L95-L108

module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Lift
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set
public import Mathlib.Algebra.Order.Field.Rat
public import Definitions.hex_90.hex_36.Def_ErdosPaperI_RationalFarkas
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open FiniteLP FiniteLP.Rat
universe u v
variable {J : Type u} {N : Type v}

theorem FiniteLP.Rat.sum_dite_subtype {J : Type u} [Fintype J] (p : J → Prop) [DecidablePred p]
    (f : {j : J // p j} → ℚ) :
    ∑ j : J, (if h : p j then f ⟨j, h⟩ else 0) = ∑ j : {j : J // p j}, f j := by sorry
