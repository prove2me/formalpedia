-- Prove2me | Theorems.hex_3c.hex_97.Thm_Scott1982_InfoSys_ApproximableMap_ext_iff_toElement
-- name    : Scott1982.InfoSys.ApproximableMap.ext_iff_toElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:12:11.304605+00:00
-- url     : https://prove2.me/theorems/3c97ff3a-16ee-58e0-a3eb-98df06469c46
-- title:
--   Approximable Map: ext iff to Element
-- statement:
--   **Proposition 5.3(ii).** `f = g` iff `f(x) = g(x)` for all elements `x`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition53.lean#L117-L128
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition53.lean#L117-L128

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open Scott1982.InfoSys.ApproximableMap
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {A : InfoSys α} {B : InfoSys β}

theorem Scott1982.InfoSys.ApproximableMap.ext_iff_toElement (f g : ApproximableMap A B) :
    f = g ↔ ∀ x : A.Element, f.toElement x = g.toElement x := by sorry
