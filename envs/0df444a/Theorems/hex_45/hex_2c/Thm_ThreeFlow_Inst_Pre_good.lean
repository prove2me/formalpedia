-- Prove2me | Theorems.hex_45.hex_2c.Thm_ThreeFlow_Inst_Pre_good
-- name    : ThreeFlow.Inst.Pre.good
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:00:39.737095+00:00
-- url     : https://prove2.me/theorems/452ca153-aac2-52a3-a5da-d5831892c9a9
-- title:
--   Pre: good
-- statement:
--   The Pre construction uses the good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L86-L88
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L86-L88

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
open ThreeFlow.Inst
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.Inst.Pre.good {I : Inst V E} (h : I.Pre) (hroot : RootOK (I.d {I.z}) (I.β I.z))
    (hcuts : ∀ A ⊆ I.W, A.Nonempty → A ≠ I.W → CutOK (I.d A) (I.bs A)) : I.Good := by sorry
