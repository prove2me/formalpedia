-- Prove2me | Theorems.hex_21.hex_2f.Thm_FiniteLP_Rat_discarded_value_le
-- name    : FiniteLP.Rat.discarded_value_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:53:44.497012+00:00
-- url     : https://prove2.me/theorems/212f19f2-2466-4a6a-97c4-b2431e2b9f0c
-- title:
--   Rat: discarded value le
-- statement:
--   **(C2) V-CLEAN.** Discarding the objects `D` that each touch the bad resource set `B` (total
--   incidence ≥ 1 on `B`) and each carry gain ≤ `M` loses primal value at most `M·|B|`. Coverage is
--   literal fractional load, not an injection.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L143-L173
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/RationalLP.lean#L143-L173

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

theorem FiniteLP.Rat.discarded_value_le (p : PrimalFeasible A) (D : Finset I) (B : Finset E) (M : K)
    (hA : ∀ i e, 0 ≤ A i e) (hM : 0 ≤ M)
    (hg : ∀ i ∈ D, g i ≤ M)
    (hcover : ∀ i ∈ D, 1 ≤ ∑ e ∈ B, A i e) :
    (∑ i ∈ D, g i * p.weight i) ≤ M * (B.card : K) := by sorry
