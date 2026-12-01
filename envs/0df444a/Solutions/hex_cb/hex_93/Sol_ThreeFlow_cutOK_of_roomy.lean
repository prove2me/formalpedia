-- Prove2me | solution 1 for ThreeFlow.cutOK_of_roomy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:02:17.516677+00:00
-- url     : https://prove2.me/submissions/8dccd46a-20c9-4544-ba98-160de8dfe531

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
namespace ThreeFlow
theorem _root_.solution {d : ℕ} {b : ZMod 3} (h : Roomy d b) (b' : ZMod 3) : CutOK d b' := by
  rcases h with h | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact Or.inl (by omega)
end ThreeFlow
