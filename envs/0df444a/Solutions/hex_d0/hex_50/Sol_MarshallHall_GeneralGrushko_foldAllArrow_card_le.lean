-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldAllArrow_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:31:01.914493+00:00
-- url     : https://prove2.me/submissions/afdbc313-f844-436c-bc1d-6b3e45f2f5fb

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
theorem _root_.solution {a b : V} (e₀ : AllArrow (V := V)) :
    Fintype.card (@AllArrow (foldVertex a b) (foldQuiver e₀)) ≤
      Fintype.card (AllArrow (V := V)) := by
  letI (x y : foldVertex a b) :
      Fintype (@Quiver.Hom (foldVertex a b) (foldQuiver e₀) x y) :=
    foldQuiverHomFintype e₀ x y
  exact Fintype.card_le_of_injective
    (foldAllArrowToAllArrow (a := a) (b := b) e₀)
    (foldAllArrowToAllArrow_injective e₀)
end MarshallHall.GeneralGrushko
