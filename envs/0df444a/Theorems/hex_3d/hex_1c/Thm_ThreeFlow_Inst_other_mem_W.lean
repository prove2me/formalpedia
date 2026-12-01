-- Prove2me | Theorems.hex_3d.hex_1c.Thm_ThreeFlow_Inst_other_mem_W
-- name    : ThreeFlow.Inst.other_mem_W
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:38:57.353685+00:00
-- url     : https://prove2.me/theorems/3d1c69c2-deb6-5e75-8966-b9a61a193813
-- title:
--   Inst: other mem W
-- statement:
--   The Inst construction uses the other mem W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSix.lean#L65-L67
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSix.lean#L65-L67

module
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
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

theorem ThreeFlow.Inst.other_mem_W (hI : I.Good) {x : V} {e : E} (he : e ∈ I.M.cut {x})
    (hz : other I.M x e ≠ I.z) : other I.M x e ∈ I.W := by sorry
