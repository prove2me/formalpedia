-- Prove2me | Theorems.hex_28.hex_25.Thm_ThreeFlow_Inst_solvable_step
-- name    : ThreeFlow.Inst.solvable_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:47:26.632732+00:00
-- url     : https://prove2.me/theorems/2825e891-3298-5587-95b8-dc6de53adf7d
-- title:
--   Inst: solvable step
-- statement:
--   One step of the induction: a good instance is solvable if all instances of smaller measure
--   are.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMain.lean#L31-L76
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMain.lean#L31-L76

module
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
public import Definitions.hex_29.hex_29.Def_ThreeFlowLib_ThreeFlowMain
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
open ThreeFlow.Inst
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.Inst.solvable_step {I : Inst V E} (ih : I.IH) (hI : I.Good) : I.Solvable := by sorry
