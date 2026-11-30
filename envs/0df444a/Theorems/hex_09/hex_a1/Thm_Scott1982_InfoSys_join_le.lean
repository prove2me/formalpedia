-- Prove2me | Theorems.hex_09.hex_a1.Thm_Scott1982_InfoSys_join_le
-- name    : Scott1982.InfoSys.join_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:17:26.100196+00:00
-- url     : https://prove2.me/theorems/09a1e1fc-3179-5c5a-bacd-d7d74d59c760
-- title:
--   Info Sys: join le
-- statement:
--   The Info Sys construction uses the join le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L157-L167
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid43.lean#L157-L167

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_0e.hex_6f.Def_Scott1982_Factoid42
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.join_le (x y z : sys.Element)
    (h : sys.IsFinitelyConsistent (x.carrier ∪ y.carrier))
    (hx : x ≤ z) (hy : y ≤ z) : sys.join x y h ≤ z := by sorry
