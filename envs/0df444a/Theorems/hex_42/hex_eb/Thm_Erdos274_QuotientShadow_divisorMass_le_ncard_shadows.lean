-- Prove2me | Theorems.hex_42.hex_eb.Thm_Erdos274_QuotientShadow_divisorMass_le_ncard_shadows
-- name    : Erdos274.QuotientShadow.divisorMass_le_ncard_shadows
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:10:05.127273+00:00
-- url     : https://prove2.me/theorems/42eb7834-5ffb-4e15-804c-ae9aa840c23b
-- title:
--   Quotient Shadow: divisor Mass le ncard shadows
-- statement:
--   Lemma O with `X = 1` on `G/F`, applied to shadows.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L169-L198
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L169-L198

module
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
open scoped Pointwise
universe u v
open Erdos274.QuotientShadow
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι) (F : Subgroup G)
variable [F.Normal]

theorem Erdos274.QuotientShadow.divisorMass_le_ncard_shadows [Group.IsSolvable G] (W : Finset ι) :
    divisorMass (W.image (sz C F)) ≤ (⋃ j ∈ W, shadow C F j).ncard := by sorry
