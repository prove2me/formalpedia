-- Prove2me | Theorems.hex_46.hex_74.Thm_Scott1982_InfoSys_LamConN_exists_FunCon
-- name    : Scott1982.InfoSys.LamConN_exists_FunCon
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:26.917138+00:00
-- url     : https://prove2.me/theorems/46748650-7a1a-57b7-b9f0-a0428a957998
-- title:
--   Info Sys: Lam Con N exists Fun Con
-- statement:
--   If `u` has function tokens at stage `n`, some earlier right branch supplies FunCon.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L756-L769
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L756-L769

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)

theorem Scott1982.InfoSys.LamConN_exists_FunCon {n : ℕ} {u : Finset (RawLamToken α)}
    (hu : LamConN A n u) (hne : lamFunFinset u ≠ ∅) :
    ∃ k, k + 1 ≤ n ∧ lamAtomFinset u = ∅ ∧
      (∀ p ∈ lamFunFinset u,
        LamConN A k (listToFinset p.1) ∧ LamConN A k (listToFinset p.2)) ∧
      (∀ s ⊆ lamFunFinset u,
        LamConN A k (lamInputUnion s) → LamConN A k (lamOutputUnion s)) := by sorry
