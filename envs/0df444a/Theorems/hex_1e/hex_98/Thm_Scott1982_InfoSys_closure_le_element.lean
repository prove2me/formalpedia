-- Prove2me | Theorems.hex_1e.hex_98.Thm_Scott1982_InfoSys_closure_le_element
-- name    : Scott1982.InfoSys.closure_le_element
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:13:18.442402+00:00
-- url     : https://prove2.me/theorems/1e981cb9-7381-58ab-942e-f6482bd96bfe
-- title:
--   Info Sys: closure le element
-- statement:
--   Finite approximations below `x` really do approximate `x`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid36.lean#L39-L42
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid36.lean#L39-L42

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_e3.hex_9e.Def_Scott1982_Factoid36
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.closure_le_element (x : sys.Element) {u : Finset α} (hu : u ∈ sys.Con)
    (hsub : ↑u ⊆ x.carrier) : sys.closure u hu ≤ x := by sorry
