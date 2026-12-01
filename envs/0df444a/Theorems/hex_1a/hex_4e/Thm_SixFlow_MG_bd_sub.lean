-- Prove2me | Theorems.hex_1a.hex_4e.Thm_SixFlow_MG_bd_sub
-- name    : SixFlow.MG.bd_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:57:17.794183+00:00
-- url     : https://prove2.me/theorems/1a4e9a1a-deb6-5099-97dd-fca82f5c3522
-- title:
--   MG: bd sub
-- statement:
--   The MG construction uses the bd sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L113-L114
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L113-L114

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

theorem SixFlow.MG.bd_sub (f g : E → A) : M.bd (f - g) = M.bd f - M.bd g := by sorry
