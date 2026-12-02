-- Prove2me | Theorems.hex_0c.hex_5f.Thm_FiniteGraphFreeGroup_arborescence_card
-- name    : FiniteGraphFreeGroup.arborescence_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:00:00.61123+00:00
-- url     : https://prove2.me/theorems/0c5fe8bf-39ed-58a0-9617-4d25d6831a4c
-- title:
--   Finite Graph Free Group: arborescence card
-- statement:
--   The Finite Graph Free Group construction uses the arborescence card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Proof.lean#L110-L122
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Proof.lean#L110-L122

import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open FiniteGraphFreeGroup
variable {V : Type u} [Quiver.{u} V]

theorem FiniteGraphFreeGroup.arborescence_card [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]
    (T : WideSubquiver V) [Arborescence T] :
    Fintype.card (Quiver.Total T) = Fintype.card V - 1 := by sorry
