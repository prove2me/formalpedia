-- Prove2me | Theorems.hex_26.hex_87.Thm_Scott1982_InfoSys_eq_topElement_of_isTotal
-- name    : Scott1982.InfoSys.eq_topElement_of_isTotal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:08:44.819148+00:00
-- url     : https://prove2.me/theorems/2687c36c-1f51-4fa8-8c5b-4c62173e1978
-- title:
--   Info Sys: eq top Element of is Total
-- statement:
--   When `⊤` exists, it is the unique total element.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean#L44-L46
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean#L44-L46

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.eq_topElement_of_isTotal (h : sys.AllConsistent) {x : sys.Element}
    (hx : sys.IsTotal x) : x = sys.topElement h := by sorry
