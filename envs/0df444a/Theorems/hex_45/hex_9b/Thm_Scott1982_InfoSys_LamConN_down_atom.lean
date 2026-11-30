-- Prove2me | Theorems.hex_45.hex_9b.Thm_Scott1982_InfoSys_LamConN_down_atom
-- name    : Scott1982.InfoSys.LamConN_down_atom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:31.547139+00:00
-- url     : https://prove2.me/theorems/459bfaae-4c24-51c7-9cda-701bdc38b960
-- title:
--   Info Sys: Lam Con N down atom
-- statement:
--   Atom/bot-only sets that are consistent at stage `n` are consistent at stage `0`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L772-L779
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L772-L779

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

theorem Scott1982.InfoSys.LamConN_down_atom {n : ℕ} {u : Finset (RawLamToken α)}
    (hu : LamConN A n u) (hF : lamFunFinset u = ∅) : LamConN A 0 u := by sorry
