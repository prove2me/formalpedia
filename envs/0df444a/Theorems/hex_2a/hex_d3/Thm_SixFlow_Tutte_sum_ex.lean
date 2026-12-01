-- Prove2me | Theorems.hex_2a.hex_d3.Thm_SixFlow_Tutte_sum_ex
-- name    : SixFlow.Tutte.sum_ex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:53:56.161849+00:00
-- url     : https://prove2.me/theorems/2ad319eb-6018-542e-95a8-ba0ca05c7e14
-- title:
--   Tutte: sum ex
-- statement:
--   The Tutte construction uses the sum ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L73-L76
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L73-L76

module
public import Mathlib
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.Tutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem SixFlow.Tutte.sum_ex (ψ : G.Dart → ℤ) (ha : ∀ d, ψ d.symm = -ψ d) : ∑ v, ex ψ v = 0 := by sorry
