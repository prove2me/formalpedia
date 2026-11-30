-- Prove2me | solution 1 for FiniteLP.Rat.slack_dem_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:28:52.957165+00:00
-- url     : https://prove2.me/submissions/6a89300b-22d8-4c07-926f-98913eeb8d04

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
namespace FiniteLP.Rat
theorem _root_.solution (p : PrimalFeasible A) (d : DualFeasible A g) (i : I) :
    0 ≤ p.weight i * ((∑ e, A i e * d.price e) - g i) :=
  mul_nonneg (p.weight_nonneg i) (sub_nonneg.mpr (d.demand i))
end FiniteLP.Rat
