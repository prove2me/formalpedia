-- Prove2me | Theorems.hex_04.hex_67.Thm_LeanModelChecking_or_mpr_right
-- name    : LeanModelChecking.or_mpr.right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-20T22:45:33.02075+00:00
-- url     : https://prove2.me/theorems/046707e7-dba1-44a8-a8c2-148df1e77dd3
-- title:
--   or mpr: right
-- statement:
--   The or mpr construction uses the right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/LeanModelChecking/NNFABW.lean#L1267-L1278
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/LeanModelChecking/NNFABW.lean#L1267-L1278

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
open LeanModelChecking.or_mpr
variable {S} [DecidableEq S] {φ₁ φ₂ : NNF S} {w : ℕ → Letter S}
omit [DecidableEq S]

theorem LeanModelChecking.or_mpr.right : φ₂.toABW.language w → (φ₁.or φ₂).toABW.language w := by sorry
