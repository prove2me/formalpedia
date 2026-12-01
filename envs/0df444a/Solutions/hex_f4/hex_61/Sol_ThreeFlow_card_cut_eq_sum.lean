-- Prove2me | solution 1 for ThreeFlow.card_cut_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:03:20.450933+00:00
-- url     : https://prove2.me/submissions/993c88cc-a015-441a-be5f-a8a9d8fe9db0

module
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (A : Finset V) :
    (M.cut A).card = ∑ e ∈ M.act,
      if (M.src e ∈ A ∧ M.tgt e ∉ A) ∨ (M.src e ∉ A ∧ M.tgt e ∈ A) then 1 else 0 := by
  rw [MG.cut, card_filter]
end ThreeFlow
