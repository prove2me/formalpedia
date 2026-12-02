-- Prove2me | Theorems.hex_3d.hex_83.Thm_MarshallHall_GeneralGrushko_separated_generators_of_hasReducedNullFold
-- name    : MarshallHall.GeneralGrushko.separated_generators_of_hasReducedNullFold
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:29:29.345382+00:00
-- url     : https://prove2.me/theorems/3d8302e3-f8aa-56ce-91dd-0995fad092d1
-- title:
--   General Grushko: separated generators of has Reduced Null Fold
-- statement:
--   The General Grushko construction uses the separated generators of has Reduced Null Fold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFull.lean#L370-L439
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFull.lean#L370-L439

import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
import Definitions.hex_5a.hex_13.Def_MarshallHall_GrushkoUnsafe
import Definitions.hex_b6.hex_6d.Def_MarshallHall_GrushkoFull
set_option autoImplicit true
set_option maxHeartbeats 1000000
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.separated_generators_of_hasReducedNullFold
    (hred : HasReducedNullFold (G := G) (H := H)) :
    HasSeparatedReduction (G := G) (H := H) := by sorry
