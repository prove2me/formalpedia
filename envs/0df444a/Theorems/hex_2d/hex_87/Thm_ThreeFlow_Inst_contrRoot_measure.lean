-- Prove2me | Theorems.hex_2d.hex_87.Thm_ThreeFlow_Inst_contrRoot_measure
-- name    : ThreeFlow.Inst.contrRoot_measure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:16:11.392159+00:00
-- url     : https://prove2.me/theorems/2d87f8e5-7a73-5c9c-8f13-df0dc6621e28
-- title:
--   Inst: contr Root measure
-- statement:
--   The Inst construction uses the contr Root measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L146-L170
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L146-L170

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {g : E → ZMod 3}

theorem ThreeFlow.Inst.contrRoot_measure (hI : I.Pre) (hAW : A ⊆ I.W) (hne : A ≠ I.W) :
    (I.contrRoot A g).measure < I.measure := by sorry
