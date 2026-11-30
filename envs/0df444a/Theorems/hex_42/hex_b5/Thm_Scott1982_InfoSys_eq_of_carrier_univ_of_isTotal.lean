-- Prove2me | Theorems.hex_42.hex_b5.Thm_Scott1982_InfoSys_eq_of_carrier_univ_of_isTotal
-- name    : Scott1982.InfoSys.eq_of_carrier_univ_of_isTotal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:09:27.329263+00:00
-- url     : https://prove2.me/theorems/42b58db6-4f23-5f89-849f-19d120c94559
-- title:
--   Info Sys: eq of carrier univ of is Total
-- statement:
--   Conversely: any total element equals an element with carrier `D`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean#L62-L64
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean#L62-L64

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.eq_of_carrier_univ_of_isTotal {x t : sys.Element}
    (hx : x.carrier = Set.univ) (ht : sys.IsTotal t) : t = x := by sorry
