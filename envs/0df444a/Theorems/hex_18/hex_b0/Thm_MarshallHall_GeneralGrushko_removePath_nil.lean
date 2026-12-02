-- Prove2me | Theorems.hex_18.hex_b0.Thm_MarshallHall_GeneralGrushko_removePath_nil
-- name    : MarshallHall.GeneralGrushko.removePath_nil
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:23:25.502512+00:00
-- url     : https://prove2.me/theorems/18b0d045-20fd-578d-80ff-87100e6e2a3f
-- title:
--   General Grushko: remove Path nil
-- statement:
--   The General Grushko construction uses the remove Path nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L632-L637
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L632-L637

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

theorem MarshallHall.GeneralGrushko.removePath_nil {v : V} (e₀ : AllArrow (V := V))
    (ha : allArrowSource e₀ = v) (hn : allArrowTarget e₀ ≠ v)
    {x : V} :
    removePath e₀ ha hn (@Quiver.Path.nil V qV x) =
      @Quiver.Path.nil (RemovedVertex v) (removeQuiver e₀ ha hn) _ := by sorry
