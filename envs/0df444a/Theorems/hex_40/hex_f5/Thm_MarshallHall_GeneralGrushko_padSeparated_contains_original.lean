-- Prove2me | Theorems.hex_40.hex_f5.Thm_MarshallHall_GeneralGrushko_padSeparated_contains_original
-- name    : MarshallHall.GeneralGrushko.padSeparated_contains_original
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:57.095033+00:00
-- url     : https://prove2.me/theorems/40f5e917-b6b1-5fd8-b9e5-bcc4aff43406
-- title:
--   General Grushko: pad Separated contains original
-- statement:
--   The General Grushko construction uses the pad Separated contains original property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L226-L229
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoEdge.lean#L226-L229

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

theorem MarshallHall.GeneralGrushko.padSeparated_contains_original {m n : ℕ} (h : m ≤ n)
    (s : Fin m → Sum G H) (i : Fin m) :
    padSeparated h s ⟨i.val, lt_of_lt_of_le i.isLt h⟩ = s i := by sorry
