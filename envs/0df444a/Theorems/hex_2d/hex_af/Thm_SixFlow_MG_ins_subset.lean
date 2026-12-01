-- Prove2me | Theorems.hex_2d.hex_af.Thm_SixFlow_MG_ins_subset
-- name    : SixFlow.MG.ins_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:56:58.366367+00:00
-- url     : https://prove2.me/theorems/2daf04b3-f68a-56b9-ad75-b8bcb8e0e5ab
-- title:
--   MG: ins subset
-- statement:
--   The MG construction uses the ins subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L72-L72
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L72-L72

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}

theorem SixFlow.MG.ins_subset (T : Finset V) : M.ins T ⊆ M.act := by sorry
