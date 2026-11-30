-- Prove2me | Theorems.hex_03.hex_27.Thm_BooleanIsoperimetry_CoherentGap_negativeIndex_injective
-- name    : BooleanIsoperimetry.CoherentGap.negativeIndex_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T07:22:08.002209+00:00
-- url     : https://prove2.me/theorems/0327e8fd-bafe-4a53-a3b1-ec793af711d4
-- title:
--   Coherent Gap: negative Index injective
-- statement:
--   The Coherent Gap construction uses the negative Index injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BooleanIsoperimetry/ConwayGuyCoherentGap.lean#L198-L211
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BooleanIsoperimetry/ConwayGuyCoherentGap.lean#L198-L211

module
public import Definitions.hex_7c.hex_2c.Def_LeanPool_BooleanIsoperimetry_CoherentGap
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_b5.hex_8d.Def_LeanPool_BooleanIsoperimetry_ConwayGuyCoherentGap
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open BooleanIsoperimetry BooleanIsoperimetry.CoherentGap

theorem BooleanIsoperimetry.CoherentGap.negativeIndex_injective (offset : ℕ) :
    Function.Injective (negativeIndex offset) := by sorry
