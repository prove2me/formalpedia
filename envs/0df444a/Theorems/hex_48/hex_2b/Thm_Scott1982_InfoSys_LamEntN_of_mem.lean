-- Prove2me | Theorems.hex_48.hex_2b.Thm_Scott1982_InfoSys_LamEntN_of_mem
-- name    : Scott1982.InfoSys.LamEntN_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:37.099574+00:00
-- url     : https://prove2.me/theorems/482bda25-ab89-56a5-b0e3-2bb335767e6d
-- title:
--   Info Sys: Lam Ent N of mem
-- statement:
--   Membership entailment at a fixed stage (Scott (v) / ent_refl on raw tokens).
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L815-L852
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L815-L852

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

theorem Scott1982.InfoSys.LamEntN_of_mem {n : ℕ} {u : Finset (RawLamToken α)} {t : RawLamToken α}
    (hu : LamConN A n u) (ht : t ∈ u) : LamEntN A n u t := by sorry
