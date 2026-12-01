-- Prove2me | Theorems.hex_0e.hex_ec.Thm_SixFlow_Tutte_dvd_ex
-- name    : SixFlow.Tutte.dvd_ex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:53:53.693183+00:00
-- url     : https://prove2.me/theorems/0eec08e1-39ff-5653-b1bf-26af266f3d1c
-- title:
--   Tutte: dvd ex
-- statement:
--   The Tutte construction uses the dvd ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L137-L142
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L137-L142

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

theorem SixFlow.Tutte.dvd_ex {k : ℕ} {φ : G.Dart → ZMod k} {ψ : G.Dart → ℤ} (hψ : Good k φ ψ)
    (hc : ∀ v, ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst = v), φ d = 0) (v : V) :
    (k : ℤ) ∣ ex ψ v := by sorry
