-- Prove2me | Theorems.hex_20.hex_c8.Thm_Scott1982_InfoSys_le_inf
-- name    : Scott1982.InfoSys.le_inf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:12:11.891905+00:00
-- url     : https://prove2.me/theorems/20c80773-a9e4-5ed6-9869-c6de42d5031b
-- title:
--   Info Sys: le inf
-- statement:
--   The Info Sys construction uses the le inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L40-L41
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid41.lean#L40-L41

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.le_inf {x y z : sys.Element} (hxy : x ≤ y) (hxz : x ≤ z) : x ≤ sys.inf y z := by sorry
