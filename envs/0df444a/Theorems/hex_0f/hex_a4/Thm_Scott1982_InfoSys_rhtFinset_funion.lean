-- Prove2me | Theorems.hex_0f.hex_a4.Thm_Scott1982_InfoSys_rhtFinset_funion
-- name    : Scott1982.InfoSys.rhtFinset_funion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:14.394058+00:00
-- url     : https://prove2.me/theorems/0fa4eae3-9867-5835-95ac-943fb088a07c
-- title:
--   Info Sys: rht Finset funion
-- statement:
--   The Info Sys construction uses the rht Finset funion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Sum.lean#L338-L350
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Sum.lean#L338-L350

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)

theorem Scott1982.InfoSys.rhtFinset_funion (u v : Finset (SumToken α β)) :
    rhtFinset (u ∪' v) = rhtFinset u ∪' rhtFinset v := by sorry
