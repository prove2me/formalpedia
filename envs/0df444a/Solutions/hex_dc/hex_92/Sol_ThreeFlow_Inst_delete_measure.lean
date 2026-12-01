-- Prove2me | solution 1 for ThreeFlow.Inst.delete_measure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:08:09.656422+00:00
-- url     : https://prove2.me/submissions/b2a332d4-6cc8-4e34-8700-49621f4423c1

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_6e.hex_26.Thm_ThreeFlow_rootOK_le


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
namespace ThreeFlow.Inst
theorem _root_.solution {I : Inst V E} (hI : I.Good) {e : E} (he : e ∈ I.M.act) (s : ZMod 3) :
    (I.delete e s).measure < I.measure := by
  have h1 : (I.delete e s).M.act.card + 1 = I.M.act.card := card_erase_add_one he
  have h2 := rootOK_le hI.root
  simp only [measure] at *
  have h3 : (I.delete e s).S = I.S := rfl
  rw [h3]
  omega
end ThreeFlow.Inst
