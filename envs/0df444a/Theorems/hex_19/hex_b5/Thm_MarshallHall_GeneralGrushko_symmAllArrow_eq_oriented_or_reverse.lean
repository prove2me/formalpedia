-- Prove2me | Theorems.hex_19.hex_b5.Thm_MarshallHall_GeneralGrushko_symmAllArrow_eq_oriented_or_reverse
-- name    : MarshallHall.GeneralGrushko.symmAllArrow_eq_oriented_or_reverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:11.067958+00:00
-- url     : https://prove2.me/theorems/19b5ab64-93a0-5973-b89c-f84eb0fa8c10
-- title:
--   General Grushko: symm All Arrow eq oriented or reverse
-- statement:
--   The General Grushko construction uses the symm All Arrow eq oriented or reverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L843-L853
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L843-L853

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.symmAllArrow_eq_oriented_or_reverse {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y) :
    symmAllArrow e = symmOrientedArrow e ∨
      symmAllArrow e = allArrowReverse (symmOrientedArrow e) := by sorry
