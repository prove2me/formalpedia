-- Prove2me | Theorems.hex_13.hex_13.Thm_MarshallHall_GeneralGrushko_separated_generators_of_hasSafeNullFold
-- name    : MarshallHall.GeneralGrushko.separated_generators_of_hasSafeNullFold
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:29:55.662461+00:00
-- url     : https://prove2.me/theorems/13133802-ab06-5292-a79e-a3a3147bfc39
-- title:
--   General Grushko: separated generators of has Safe Null Fold
-- statement:
--   The General Grushko construction uses the separated generators of has Safe Null Fold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReductionChain.lean#L160-L248
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReductionChain.lean#L160-L248

import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
set_option autoImplicit true
set_option maxHeartbeats 1000000
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.separated_generators_of_hasSafeNullFold
    (hsafe : HasSafeNullFold (G := G) (H := H)) :
    HasSeparatedReduction (G := G) (H := H) := by sorry
