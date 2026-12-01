-- Prove2me | solution 1 for ThreeFlow.type_acc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:47:03.934001+00:00
-- url     : https://prove2.me/submissions/a8b76a73-79a0-491c-9903-fa26f0f9e11b

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
namespace ThreeFlow
theorem _root_.solution {d : ℕ} {b : ZMod 3} (h : (d = 5 ∧ b = 1) ∨ (d = 6 ∧ b = -1)) :
    CutOK (d - 1) (b - 1) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, by decide⟩)
  · exact Or.inr (Or.inl ⟨rfl, by decide⟩)
end ThreeFlow
