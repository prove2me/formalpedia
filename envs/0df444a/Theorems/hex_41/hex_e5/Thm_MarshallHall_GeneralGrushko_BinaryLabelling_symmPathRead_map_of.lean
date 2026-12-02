-- Prove2me | Theorems.hex_41.hex_e5.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_symmPathRead_map_of
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.symmPathRead_map_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:36.162233+00:00
-- url     : https://prove2.me/theorems/41e50262-2b0f-5b52-82b5-e78cd6845568
-- title:
--   Binary Labelling: symm Path Read map of
-- statement:
--   The Binary Labelling construction uses the symm Path Read map of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L201-L215
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L201-L215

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

theorem MarshallHall.GeneralGrushko.BinaryLabelling.symmPathRead_map_of {a b : V}
    (p : @Quiver.Path V _ a b) :
    L.symmPathRead
        ((@Quiver.Symmetrify.of V _).mapPath p) = L.pathRead p := by sorry
