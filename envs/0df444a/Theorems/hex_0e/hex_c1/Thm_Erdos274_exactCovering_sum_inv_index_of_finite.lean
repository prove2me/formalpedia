-- Prove2me | Theorems.hex_0e.hex_c1.Thm_Erdos274_exactCovering_sum_inv_index_of_finite
-- name    : Erdos274.exactCovering_sum_inv_index_of_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:51.119673+00:00
-- url     : https://prove2.me/theorems/0ec1ffd7-bb44-424a-a8b4-872cdaa1b849
-- title:
--   Erdos274: exact Covering sum inv index of finite
-- statement:
--   In a finite exact cover, the reciprocals of the subgroup indices sum to one.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean#L101-L121
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean#L101-L121

module
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]
variable {ι : Type v} [Fintype ι]

theorem Erdos274.exactCovering_sum_inv_index_of_finite (P : Group.ExactCovering G ι) :
    ∑ i, ((P.parts i).index : ℚ)⁻¹ = 1 := by sorry
