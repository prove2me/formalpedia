-- Prove2me | Theorems.hex_31.hex_5b.Thm_SixFlow_MG_bd_ind_single
-- name    : SixFlow.MG.bd_ind_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:57:01.643173+00:00
-- url     : https://prove2.me/theorems/315bfabc-f193-597b-9a37-988d1027e145
-- title:
--   MG: bd ind single
-- statement:
--   The MG construction uses the bd ind single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L167-L172
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L167-L172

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

theorem SixFlow.MG.bd_ind_single {e : E} (he : e ∈ M.act) (a : A) (v : V) :
    M.bd (ind {e} a) v = (if M.tgt e = v then a else 0) - (if M.src e = v then a else 0) := by sorry
