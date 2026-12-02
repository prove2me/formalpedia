-- Prove2me | Theorems.hex_47.hex_4e.Thm_MarshallHall_GeneralGrushko_edgeRepresentativeOrientation_reverse
-- name    : MarshallHall.GeneralGrushko.edgeRepresentativeOrientation_reverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:21:13.83118+00:00
-- url     : https://prove2.me/theorems/474e48fe-821c-55f7-b2e6-6e732dc5572f
-- title:
--   General Grushko: edge Representative Orientation reverse
-- statement:
--   The General Grushko construction uses the edge Representative Orientation reverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L97-L101
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L97-L101

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.edgeRepresentativeOrientation_reverse
    (e : EdgeRepresentative (V := V)) (b : Bool) :
    allArrowReverse (edgeRepresentativeOrientation e b) =
      edgeRepresentativeOrientation e (!b) := by sorry
