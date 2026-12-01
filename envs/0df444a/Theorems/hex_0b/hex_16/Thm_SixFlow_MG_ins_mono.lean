-- Prove2me | Theorems.hex_0b.hex_16.Thm_SixFlow_MG_ins_mono
-- name    : SixFlow.MG.ins_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:56:58.425353+00:00
-- url     : https://prove2.me/theorems/0b169e6f-aaff-5596-8376-50e9edc613e9
-- title:
--   MG: ins mono
-- statement:
--   The MG construction uses the ins mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L74-L77
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L74-L77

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

theorem SixFlow.MG.ins_mono {T T' : Finset V} (h : T ⊆ T') : M.ins T ⊆ M.ins T' := by sorry
