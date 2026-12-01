-- Prove2me | Theorems.hex_21.hex_04.Thm_ThreeFlow_Inst_solvable_of_stuckP
-- name    : ThreeFlow.Inst.solvable_of_stuckP
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:46:19.687743+00:00
-- url     : https://prove2.me/theorems/21043cf2-78c6-549f-9937-ffe367fce5c4
-- title:
--   Inst: solvable of stuck P
-- statement:
--   The final case: every non-root vertex has type `(5, 1)` or `(6, -1)` and every root edge
--   leaves its non-root end.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L70-L159
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L70-L159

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

theorem ThreeFlow.Inst.solvable_of_stuckP (ih : I.IH) (hI : I.Good) (hR : I.NoTight) (hdig : I.NoDigon)
    (hW2 : 2 ≤ I.W.card)
    (htype : ∀ w ∈ I.W, (I.d {w} = 5 ∧ I.β w = 1) ∨ (I.d {w} = 6 ∧ I.β w = -1))
    (hout : ∀ u ∈ I.W, ∀ e ∈ I.M.cut {u}, e ∈ I.M.cut {I.z} → kappa I.M I.D u e = -1)
    (hndef : ¬ Deficient (I.d {I.z}) (I.β I.z)) : I.Solvable := by sorry
