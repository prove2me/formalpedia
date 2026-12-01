-- Prove2me | Theorems.hex_3e.hex_f2.Thm_ThreeFlow_Inst_solvable_of_reduced
-- name    : ThreeFlow.Inst.solvable_of_reduced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:47:12.004187+00:00
-- url     : https://prove2.me/theorems/3ef2b56a-aa72-5bfa-9508-9d4a8d4ea468
-- title:
--   Inst: solvable of reduced
-- statement:
--   The Inst construction uses the solvable of reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L249-L425
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L249-L425

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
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

theorem ThreeFlow.Inst.solvable_of_reduced (ih : I.IH) (hI : I.Good) (hR : I.NoTight) (hdig : I.NoDigon)
    (hW2 : 2 ≤ I.W.card) (h40 : ∀ u ∈ I.W, ¬ (I.d {u} = 4 ∧ I.β u = 0))
    (hndef : ¬ Deficient (I.d {I.z}) (I.β I.z)) : I.Solvable := by sorry
