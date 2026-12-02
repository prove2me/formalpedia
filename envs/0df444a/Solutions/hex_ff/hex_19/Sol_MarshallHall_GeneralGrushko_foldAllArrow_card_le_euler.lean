-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.foldAllArrow_card_le_euler
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:24:03.273211+00:00
-- url     : https://prove2.me/submissions/7e089650-9c06-44cd-96b8-6495bb085fce

import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Theorems.hex_c5.hex_96.Thm_MarshallHall_GeneralGrushko_foldAllArrow_card_add_two_le
import Theorems.hex_a9.hex_97.Thm_MarshallHall_GeneralGrushko_foldQuotient_card_add_one_eq


set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {V : Type u} [Fintype V]
    [qV : Quiver V] [hV : HasInvolutiveReverse V]
    [∀ a b : V, Fintype (a ⟶ b)] {n : ℕ}
    {a b : V} (e₀ : AllArrow (V := V)) (hab : a ≠ b)
    (hfree : ∀ e : AllArrow (V := V), allArrowReverse e ≠ e)
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1)) :
    Fintype.card (@AllArrow (foldVertex a b) (foldQuiver e₀)) ≤
      2 * (n + Fintype.card (foldVertex a b) - 1) := by
  have hedge := foldAllArrow_card_add_two_le (a := a) (b := b) e₀ (hfree e₀)
  have hv := foldQuotient_card_add_one_eq (a := a) (b := b) hab
  omega
end MarshallHall.GeneralGrushko
