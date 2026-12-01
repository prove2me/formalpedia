-- Prove2me | Theorems.hex_23.hex_9e.Thm_ThreeFlow_Inst_outVal_spec
-- name    : ThreeFlow.Inst.outVal_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:33:53.894043+00:00
-- url     : https://prove2.me/theorems/239eec50-f0d0-5e53-8f5c-353df82094d8
-- title:
--   Inst: out Val spec
-- statement:
--   The Inst construction uses the out Val spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L148-L158
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L148-L158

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

theorem ThreeFlow.Inst.outVal_spec {M : MG V E} {q : E} {x v : V} (h : Ends M q x v) (hxv : x ≠ v) :
    outVal M x q ≠ 0 ∧ kappa M (fun _ => outVal M x q) x q = -1 ∧
      kappa M (fun _ => outVal M x q) v q = 1 := by sorry
