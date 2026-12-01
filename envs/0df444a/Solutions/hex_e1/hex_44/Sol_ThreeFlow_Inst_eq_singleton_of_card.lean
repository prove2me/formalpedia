-- Prove2me | solution 1 for ThreeFlow.Inst.eq_singleton_of_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:34:10.583351+00:00
-- url     : https://prove2.me/submissions/87ae02c6-dc86-4e2f-8758-deb3ba4cbe07

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
namespace ThreeFlow.Inst
theorem _root_.solution {A : Finset V} (hne : A.Nonempty) (h : ¬ 2 ≤ A.card) {x : V}
    (hx : x ∈ A) : A = {x} := by
  obtain ⟨a, rfl⟩ := card_eq_one.mp (show A.card = 1 by have := hne.card_pos; omega)
  rw [mem_singleton.mp hx]
end ThreeFlow.Inst
