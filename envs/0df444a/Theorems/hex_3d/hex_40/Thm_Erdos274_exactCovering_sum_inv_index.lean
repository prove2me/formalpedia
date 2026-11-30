-- Prove2me | Theorems.hex_3d.hex_40.Thm_Erdos274_exactCovering_sum_inv_index
-- name    : Erdos274.exactCovering_sum_inv_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:06:50.437712+00:00
-- url     : https://prove2.me/theorems/3d4088de-7749-469b-995a-fc5e9486976d
-- title:
--   Erdos274: exact Covering sum inv index
-- statement:
--   Every exact finite coset cover has reciprocal index sum one, even in an infinite group.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean#L149-L154
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Counting/Volume.lean#L149-L154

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

theorem Erdos274.exactCovering_sum_inv_index {G : Type u} [Group G]
    {i : Type v} [Fintype i] (P : Group.ExactCovering G i) :
    ∑ j, ((P.parts j).index : ℚ)⁻¹ = 1 := by sorry
