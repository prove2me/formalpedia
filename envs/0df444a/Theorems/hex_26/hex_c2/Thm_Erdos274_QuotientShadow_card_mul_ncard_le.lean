-- Prove2me | Theorems.hex_26.hex_c2.Thm_Erdos274_QuotientShadow_card_mul_ncard_le
-- name    : Erdos274.QuotientShadow.card_mul_ncard_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:28:08.739347+00:00
-- url     : https://prove2.me/theorems/26c2f795-3cfe-57ca-9f1c-6696f58cd0b9
-- title:
--   Quotient Shadow: card mul ncard le
-- statement:
--   `F`-cosets met by non-universal parts contain only non-universal points.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L131-L139
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L131-L139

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

theorem Erdos274.QuotientShadow.card_mul_ncard_le (W : Finset ι) (hW : ∀ j ∈ W, ¬ F ≤ C.parts j)
    (Ω : Set (G ⧸ F)) (hΩ : ∀ δ ∈ Ω, ∃ j ∈ W, δ ∈ shadow C F j) :
    Nat.card F * Ω.ncard ≤ ∑ j ∈ nonUniv C F, Nat.card (C.parts j) := by sorry
