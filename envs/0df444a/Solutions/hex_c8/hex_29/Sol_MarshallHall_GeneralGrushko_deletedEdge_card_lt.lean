-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.deletedEdge_card_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:30:56.689864+00:00
-- url     : https://prove2.me/submissions/d80e7d2b-4b71-4e47-bdae-4ecc674e02ab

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
namespace MarshallHall.GeneralGrushko
theorem _root_.solution (E : Type v) [Fintype E]
    (e₀ e₀' : E) :
    Fintype.card (deletedEdge E e₀ e₀') < Fintype.card E := by
  classical
  let f : deletedEdge E e₀ e₀' → E := fun e => e.1
  have hinj : Function.Injective f := Subtype.coe_injective
  have hnot_surj : ¬ Function.Surjective f := by
    intro hsurj
    obtain ⟨e, he⟩ := hsurj e₀
    change e.1 = e₀ at he
    exact e.2.1 he
  exact Fintype.card_lt_of_injective_not_surjective f hinj hnot_surj
end MarshallHall.GeneralGrushko
