-- Prove2me | Theorems.hex_47.hex_62.Thm_SixFlow_Tutte_sum_ex_set
-- name    : SixFlow.Tutte.sum_ex_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:53:54.251275+00:00
-- url     : https://prove2.me/theorems/476201a7-346c-5e39-8339-8ccf889d84a8
-- title:
--   Tutte: sum ex set
-- statement:
--   The Tutte construction uses the sum ex set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L78-L103
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L78-L103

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

theorem SixFlow.Tutte.sum_ex_set (ψ : G.Dart → ℤ) (ha : ∀ d, ψ d.symm = -ψ d) (R : Finset V) :
    ∑ v ∈ R, ex ψ v = ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst ∈ R ∧ d.snd ∉ R), ψ d := by sorry
