-- Prove2me | Theorems.hex_33.hex_f6.Thm_MarshallHall_GeneralGrushko_roseVertex_card
-- name    : MarshallHall.GeneralGrushko.roseVertex_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:20:20.599391+00:00
-- url     : https://prove2.me/theorems/33f68c13-b0d4-5ba4-93e0-8b11109a6e19
-- title:
--   General Grushko: rose Vertex card
-- statement:
--   The General Grushko construction uses the rose Vertex card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean#L88-L93
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean#L88-L93

import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.roseVertex_card {n : ℕ} (w : Fin n → List (Sum G H)) :
    Fintype.card (RoseVertex w) =
      1 + ∑ i : Fin n, ((w i).length - 1) := by sorry
