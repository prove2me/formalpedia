-- Prove2me | Theorems.hex_18.hex_0f.Thm_Scott1982_InfoSys_proposition_2_3_iv
-- name    : Scott1982.InfoSys.proposition_2_3_iv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:09:07.826184+00:00
-- url     : https://prove2.me/theorems/180fda9e-12c0-410b-af45-01083d637987
-- title:
--   Info Sys: proposition 2 3 iv
-- statement:
--   **Proposition 2.3(iv).** Transitivity of `EntSet`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean#L57-L60
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean#L57-L60

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_de.hex_ad.Def_Scott1982_Definition22
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.proposition_2_3_iv {u v w : Finset α}
    (hu : u ∈ sys.Con) (hv : v ∈ sys.Con)
    (huv : sys.EntSet u v) (hvw : sys.EntSet v w) : sys.EntSet u w := by sorry
