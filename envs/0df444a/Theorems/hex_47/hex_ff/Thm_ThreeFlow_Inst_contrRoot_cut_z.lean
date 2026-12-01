-- Prove2me | Theorems.hex_47.hex_ff.Thm_ThreeFlow_Inst_contrRoot_cut_z
-- name    : ThreeFlow.Inst.contrRoot_cut_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:15:52.324079+00:00
-- url     : https://prove2.me/theorems/47ff223f-4941-57c5-b1d4-d62498fd2c2e
-- title:
--   Inst: contr Root cut z
-- statement:
--   The Inst construction uses the contr Root cut z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L62-L71
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowTight.lean#L62-L71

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

theorem ThreeFlow.Inst.contrRoot_cut_z (hI : I.Pre) (hAW : A ⊆ I.W) :
    (I.contrRoot A g).M.cut {I.z} = I.M.cut (I.S \ A) := by sorry
