-- Prove2me | Theorems.hex_48.hex_0d.Thm_MarshallHall_GeneralGrushko_removeSymmPath_nil
-- name    : MarshallHall.GeneralGrushko.removeSymmPath_nil
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:23:41.57309+00:00
-- url     : https://prove2.me/theorems/480d786c-d348-519c-96a0-1f96de7d9203
-- title:
--   General Grushko: remove Symm Path nil
-- statement:
--   The General Grushko construction uses the remove Symm Path nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L915-L924
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L915-L924

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.removeSymmPath_nil {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    {x : Symmetrify V} :
    removeSymmPath e₀ ha hn
        (@Quiver.Path.nil (Symmetrify V)
          (@Quiver.symmetrifyQuiver V qV) x) =
      @Quiver.Path.nil (Symmetrify (RemovedVertex v))
        (@Quiver.symmetrifyQuiver (RemovedVertex v)
          (removeQuiver e₀ ha hn)) _ := by sorry
