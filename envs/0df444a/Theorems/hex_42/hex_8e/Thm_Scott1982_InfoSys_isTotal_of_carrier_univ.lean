-- Prove2me | Theorems.hex_42.hex_8e.Thm_Scott1982_InfoSys_isTotal_of_carrier_univ
-- name    : Scott1982.InfoSys.isTotal_of_carrier_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:09:20.021418+00:00
-- url     : https://prove2.me/theorems/428e1068-9819-542d-96f1-c70c340f1d8f
-- title:
--   Info Sys: is Total of carrier univ
-- statement:
--   An element whose carrier is the whole token set is total (hence the greatest element).
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean#L58-L59
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid34.lean#L58-L59

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_9f.hex_b8.Def_Scott1982_Factoid34
set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.isTotal_of_carrier_univ {x : sys.Element} (hx : x.carrier = Set.univ) :
    sys.IsTotal x := by sorry
