-- Prove2me | Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
-- name    : ThreeFlow.Inst.flip_S
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:33:14.972684+00:00
-- url     : https://prove2.me/theorems/0b46c7c1-2db6-525b-97ba-6ee6bd08605f
-- title:
--   Inst: flip S
-- statement:
--   The Inst construction uses the flip S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L68-L68
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L68-L68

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

theorem ThreeFlow.Inst.flip_S (e : E) : (I.flip e).S = I.S := by sorry

attribute [defeq] ThreeFlow.Inst.flip_S
