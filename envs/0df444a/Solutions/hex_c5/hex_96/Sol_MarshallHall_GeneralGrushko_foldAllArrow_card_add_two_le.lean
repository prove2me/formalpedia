-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldAllArrow_card_add_two_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:19:58.522738+00:00
-- url     : https://prove2.me/submissions/839f98eb-0dc1-4a17-b473-d1a318ce1560

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Theorems.hex_b1.hex_2f.Thm_MarshallHall_GeneralGrushko_deletedEdge_card_add_two_le
import Theorems.hex_e8.hex_86.Thm_MarshallHall_GeneralGrushko_foldAllArrowToDeletedEdge_injective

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
theorem _root_.solution {a b : V} (e₀ : AllArrow (V := V))
    (hfree : allArrowReverse e₀ ≠ e₀) :
    Fintype.card (@AllArrow (foldVertex a b) (foldQuiver e₀)) + 2 ≤
      Fintype.card (AllArrow (V := V)) := by
  have hfold : Fintype.card (@AllArrow (foldVertex a b) (foldQuiver e₀)) ≤
      Fintype.card (deletedEdge (AllArrow (V := V)) e₀ (allArrowReverse e₀)) := by
    exact Fintype.card_le_of_injective
      (foldAllArrowToDeletedEdge (a := a) (b := b) e₀)
      (foldAllArrowToDeletedEdge_injective e₀)
  have hdel := deletedEdge_card_add_two_le
    (AllArrow (V := V)) e₀ (allArrowReverse e₀)
    (fun h => hfree h.symm)
  omega
end MarshallHall.GeneralGrushko
