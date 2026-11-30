-- Prove2me | Theorems.hex_09.hex_84.Thm_Erdos274_CyclotomicBlock_relIndex_sup_normal
-- name    : Erdos274.CyclotomicBlock.relIndex_sup_normal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:02.960519+00:00
-- url     : https://prove2.me/theorems/0984a4fd-c050-5b2a-a82b-c2312b74b562
-- title:
--   Cyclotomic Block: rel Index sup normal
-- statement:
--   `[M ⊔ V : M] = [V : M ⊓ V]` for `V` normal.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CyclotomicBlock.lean#L97-L105
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CyclotomicBlock.lean#L97-L105

module
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Field.ZMod
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.CyclotomicBlock
open MulAction
open scoped Pointwise
universe u
variable {H : Type u} [Group H]

theorem Erdos274.CyclotomicBlock.relIndex_sup_normal [Finite H] (M V : Subgroup H) [V.Normal] :
    M.relIndex (M ⊔ V) = (M ⊓ V).relIndex V := by sorry
