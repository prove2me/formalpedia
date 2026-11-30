-- Prove2me | Theorems.hex_01.hex_2e.Thm_Scott1982_InfoSys_ApproximableMap_pairMap_unique
-- name    : Scott1982.InfoSys.ApproximableMap.pairMap_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:15:22.76386+00:00
-- url     : https://prove2.me/theorems/012ef4d3-16b5-58d0-a04a-b2eac6278afa
-- title:
--   Approximable Map: pair Map unique
-- statement:
--   Uniqueness of pairing (Scott Prop 6.2).
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L411-L428
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition62.lean#L411-L428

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
open Scott1982.InfoSys.ApproximableMap
variable {C : InfoSys γ}

theorem Scott1982.InfoSys.ApproximableMap.pairMap_unique (f : ApproximableMap C A) (g : ApproximableMap C B)
    (h : ApproximableMap C (productSystem A B))
    (hfst : comp (fstMap A B) h = f) (hsnd : comp (sndMap A B) h = g) :
    h = pairMap A B f g := by sorry
