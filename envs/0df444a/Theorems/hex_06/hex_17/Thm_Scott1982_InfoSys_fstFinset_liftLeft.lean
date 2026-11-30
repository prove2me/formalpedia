-- Prove2me | Theorems.hex_06.hex_17.Thm_Scott1982_InfoSys_fstFinset_liftLeft
-- name    : Scott1982.InfoSys.fstFinset_liftLeft
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:12:54.754532+00:00
-- url     : https://prove2.me/theorems/06175666-b624-5477-a24a-802fd7224e8e
-- title:
--   Info Sys: fst Finset lift Left
-- statement:
--   The Info Sys construction uses the fst Finset lift Left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L103-L113
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L103-L113

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_f5.hex_99.Def_Scott1982_Proposition62
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β)

theorem Scott1982.InfoSys.fstFinset_liftLeft (v : Finset α) : fstFinset A B (liftLeft A B v) = v := by sorry
