-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldAllArrow_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:27:32.928417+00:00
-- url     : https://prove2.me/submissions/f5098fa5-928e-4342-ae7a-7faa6f00b1df

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Theorems.hex_2f.hex_40.Thm_MarshallHall_GeneralGrushko_unfoldEdge_card

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) :
    Fintype.card (@AllArrow (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀)) =
      Fintype.card (AllArrow (V := V)) + 2 := by
  rw [Fintype.card_congr (unfoldAllArrowEquivEdge L e₀),
    unfoldEdge_card]
end MarshallHall.GeneralGrushko
