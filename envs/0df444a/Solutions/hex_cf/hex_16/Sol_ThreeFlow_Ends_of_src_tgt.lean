-- Prove2me | solution 1 for ThreeFlow.Ends.of_src_tgt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:31:31.93187+00:00
-- url     : https://prove2.me/submissions/be3f802e-6c4b-4282-967a-2fced9f8bf9b

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {e : E} {a b x y : V}
namespace ThreeFlow
namespace Ends
theorem _root_.solution (he : e ∈ M.act) : Ends M e (M.src e) (M.tgt e) := ⟨he, Or.inl ⟨rfl, rfl⟩⟩
end Ends
end ThreeFlow
