-- Prove2me | Theorems.hex_46.hex_8e.Thm_LeanModelChecking_or_mp
-- name    : LeanModelChecking.or_mp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-20T22:45:49.294935+00:00
-- url     : https://prove2.me/theorems/468e21c5-471a-4c07-a7bc-5072975c6b57
-- title:
--   Lean Model Checking: or mp
-- statement:
--   The Lean Model Checking construction uses the or mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/LeanModelChecking/NNFABW.lean#L1238-L1246
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/LeanModelChecking/NNFABW.lean#L1238-L1246

module
public import Definitions.hex_16.hex_80.Def_LeanPool_LeanModelChecking_LTLNNF
public import Definitions.hex_f4.hex_b2.Def_LeanPool_LeanModelChecking_ABW
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Continuity
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Order.MonotoneConvergence
public import Definitions.hex_73.hex_4b.Def_LeanPool_LeanModelChecking_NNFABW
set_option autoImplicit true
@[expose] public section
public section
open LeanModelChecking

theorem LeanModelChecking.or_mp {S} {φ₁ φ₂ : NNF S} {w} : (φ₁.or φ₂).toABW.language w
    → φ₁.toABW.language w ∨ φ₂.toABW.language w := by sorry
