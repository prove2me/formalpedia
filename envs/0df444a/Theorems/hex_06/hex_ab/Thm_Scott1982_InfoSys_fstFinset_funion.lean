-- Prove2me | Theorems.hex_06.hex_ab.Thm_Scott1982_InfoSys_fstFinset_funion
-- name    : Scott1982.InfoSys.fstFinset_funion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:09:54.739298+00:00
-- url     : https://prove2.me/theorems/06aba849-8885-5ec2-a9a3-55401bbf1789
-- title:
--   Info Sys: fst Finset funion
-- statement:
--   The Info Sys construction uses the fst Finset funion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Product.lean#L231-L245
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Product.lean#L231-L245

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)

theorem Scott1982.InfoSys.fstFinset_funion (u v : Finset (ProdToken A B)) :
    fstFinset A B (u ∪' v) = fstFinset A B u ∪' fstFinset A B v := by sorry
