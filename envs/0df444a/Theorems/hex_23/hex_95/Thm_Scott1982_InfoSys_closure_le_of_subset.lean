-- Prove2me | Theorems.hex_23.hex_95.Thm_Scott1982_InfoSys_closure_le_of_subset
-- name    : Scott1982.InfoSys.closure_le_of_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:14:43.454557+00:00
-- url     : https://prove2.me/theorems/2395eb91-5e95-5e71-b7d0-2a3f8b14a72c
-- title:
--   Info Sys: closure le of subset
-- statement:
--   Monotonicity of closure under inclusion of consistent sets.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid36.lean#L34-L36
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid36.lean#L34-L36

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_e3.hex_9e.Def_Scott1982_Factoid36
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.closure_le_of_subset {u w : Finset α} (hu : u ∈ sys.Con) (hw : w ∈ sys.Con)
    (hsub : u ⊆ w) : sys.closure u hu ≤ sys.closure w hw := by sorry
