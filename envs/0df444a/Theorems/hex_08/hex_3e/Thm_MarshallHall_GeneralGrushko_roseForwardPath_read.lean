-- Prove2me | Theorems.hex_08.hex_3e.Thm_MarshallHall_GeneralGrushko_roseForwardPath_read
-- name    : MarshallHall.GeneralGrushko.roseForwardPath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:19:16.062275+00:00
-- url     : https://prove2.me/theorems/083ef947-96c4-5890-a9fc-0540a6532093
-- title:
--   General Grushko: rose Forward Path read
-- statement:
--   The General Grushko construction uses the rose Forward Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRose.lean#L217-L221
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRose.lean#L217-L221

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.roseForwardPath_read {n : ℕ} (w : Fin n → List (Sum G H))
    (i : Fin n) :
    (roseLabelling w).pathRead (roseForwardPath w i) = factorWordProd (w i) := by sorry
