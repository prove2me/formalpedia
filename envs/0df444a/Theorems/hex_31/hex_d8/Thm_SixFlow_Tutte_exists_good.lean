-- Prove2me | Theorems.hex_31.hex_d8.Thm_SixFlow_Tutte_exists_good
-- name    : SixFlow.Tutte.exists_good
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:53:56.326463+00:00
-- url     : https://prove2.me/theorems/31d8ef57-6d15-5b29-ab8d-7252666d1569
-- title:
--   Tutte: exists good
-- statement:
--   The Tutte construction uses the exists good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L112-L135
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L112-L135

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

theorem SixFlow.Tutte.exists_good {k : ℕ} (hk : 0 < k) (φ : G.Dart → ZMod k) (ha : ∀ d, φ d.symm = -φ d) :
    ∃ ψ, Good k φ ψ := by sorry
