-- Prove2me | Theorems.hex_1c.hex_df.Thm_Scott1982_InfoSys_exists_top_iff_allConsistent
-- name    : Scott1982.InfoSys.exists_top_iff_allConsistent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:10:21.736589+00:00
-- url     : https://prove2.me/theorems/1cdffe72-5293-5c81-9d60-94b1b939ad45
-- title:
--   Info Sys: exists top iff all Consistent
-- statement:
--   **Factoid 3.4.** Top `⊤ = D` exists as an element iff every finite subset is consistent.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean#L67-L73
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean#L67-L73

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.exists_top_iff_allConsistent :
    (∃ x : sys.Element, x.carrier = Set.univ) ↔ sys.AllConsistent := by sorry
