-- Prove2me | Theorems.hex_27.hex_a6.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_loopNielsenEquivalent_read_closure_eq
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.loopNielsenEquivalent_read_closure_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:56.764497+00:00
-- url     : https://prove2.me/theorems/27a68894-e0c0-514e-8a25-4fb3da997c87
-- title:
--   Binary Labelling: loop Nielsen Equivalent read closure eq
-- statement:
--   The Binary Labelling construction uses the loop Nielsen Equivalent read closure eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L731-L735
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L731-L735

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.BinaryLabelling
variable (L : BinaryLabelling (G := G) (H := H) (V := V))

theorem MarshallHall.GeneralGrushko.BinaryLabelling.loopNielsenEquivalent_read_closure_eq {b : V} {n : ℕ}
    {x y : Fin n → Path b b} (h : LoopNielsenEquivalent x y) :
    Subgroup.closure (Set.range (L.loopRead x)) =
      Subgroup.closure (Set.range (L.loopRead y)) := by sorry
