-- Prove2me | Theorems.hex_01.hex_26.Thm_Scott1982_Factoid84_scottCon_empty_iff_consistent
-- name    : Scott1982.Factoid84.scottCon_empty_iff_consistent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:25:19.476534+00:00
-- url     : https://prove2.me/theorems/01268bee-e326-5b2f-b7e8-3b0184c2a713
-- title:
--   Factoid84: scott Con empty iff consistent
-- statement:
--   The Factoid84 construction uses the scott Con empty iff consistent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid84.lean#L154-L157
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid84.lean#L154-L157

import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_ca.hex_85.Def_Scott1982_Factoid84
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open InfoSys
open ApproximableMap
open Scott1982.Factoid84

theorem Scott1982.Factoid84.scottCon_empty_iff_consistent (r : ApproximableMap P P) :
    scottCon r ∅ ↔ ConsistentApprox r := by sorry
