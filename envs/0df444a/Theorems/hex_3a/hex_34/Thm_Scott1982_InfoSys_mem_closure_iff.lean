-- Prove2me | Theorems.hex_3a.hex_34.Thm_Scott1982_InfoSys_mem_closure_iff
-- name    : Scott1982.InfoSys.mem_closure_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:11:40.59714+00:00
-- url     : https://prove2.me/theorems/3a348b80-a3db-5e30-a5c0-9e0dbd849359
-- title:
--   Info Sys: mem closure iff
-- statement:
--   The Info Sys construction uses the mem closure iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid35.lean#L39-L40
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid35.lean#L39-L40

import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.mem_closure_iff {u : Finset α} (hu : u ∈ sys.Con) {X : α} :
    X ∈ (sys.closure u hu).carrier ↔ sys.Ent u X := by sorry
