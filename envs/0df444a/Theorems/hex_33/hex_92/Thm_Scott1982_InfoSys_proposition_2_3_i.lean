-- Prove2me | Theorems.hex_33.hex_92.Thm_Scott1982_InfoSys_proposition_2_3_i
-- name    : Scott1982.InfoSys.proposition_2_3_i
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:09:22.385386+00:00
-- url     : https://prove2.me/theorems/3392e9fd-700b-4618-9813-e74cc8bc71bc
-- title:
--   Info Sys: proposition 2 3 i
-- statement:
--   **Proposition 2.3(i).** `∅ ⊢ {Δ}`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean#L46-L50
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition23.lean#L46-L50

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_de.hex_ad.Def_Scott1982_Definition22
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)

theorem Scott1982.InfoSys.proposition_2_3_i : sys.EntSet ∅ ({sys.bot} : Finset α) := by sorry
