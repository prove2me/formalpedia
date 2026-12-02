-- Prove2me | Theorems.hex_23.hex_6c.Thm_MarshallHall_GeneralGrushko_fold_allArrow_reverse_ne
-- name    : MarshallHall.GeneralGrushko.fold_allArrow_reverse_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:24.112756+00:00
-- url     : https://prove2.me/theorems/236c4810-f938-5ea8-9d03-327499887695
-- title:
--   General Grushko: fold all Arrow reverse ne
-- statement:
--   The General Grushko construction uses the fold all Arrow reverse ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L474-L492
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L474-L492

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.fold_allArrow_reverse_ne {a b : V} (e₀ : AllArrow (V := V))
    (hfree : ∀ e : AllArrow (V := V), allArrowReverse e ≠ e) :
    letI : Fintype (foldVertex a b) := foldVertexFintype a b
    letI : Quiver (foldVertex a b) := foldQuiver e₀
    letI : HasInvolutiveReverse (foldVertex a b) := foldHasReverse e₀
    letI (x y : foldVertex a b) : Fintype (x ⟶ y) :=
      foldQuiverHomFintype e₀ x y
    ∀ e : AllArrow (V := foldVertex a b), allArrowReverse e ≠ e := by sorry
