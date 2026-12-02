-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldAllArrowToDeletedEdge_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:19:10.572648+00:00
-- url     : https://prove2.me/submissions/ff043b44-a7fe-4d82-a064-bd3d2db136ea

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_cb.hex_f8.Thm_MarshallHall_GeneralGrushko_foldAllArrowToAllArrow_injective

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
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {a b : V}
    (e₀ : AllArrow (V := V)) :
    Function.Injective (foldAllArrowToDeletedEdge (a := a) (b := b) e₀) := by
  intro e₁ e₂ h
  apply foldAllArrowToAllArrow_injective e₀
  exact congrArg Subtype.val h
end MarshallHall.GeneralGrushko
