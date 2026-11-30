-- Prove2me | Theorems.hex_02.hex_69.Thm_Scott1982_InfoSys_uncurry_curryMap
-- name    : Scott1982.InfoSys.uncurry_curryMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:20:09.860134+00:00
-- url     : https://prove2.me/theorems/02697586-27ff-5b5b-8e95-d2541342f5e9
-- title:
--   Info Sys: uncurry curry Map
-- statement:
--   **Theorem 7.2.** `h = apply ∘ ⟨(curry h) ∘ fst, snd⟩`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Theorem72.lean#L771-L937
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Theorem72.lean#L771-L937

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_f5.hex_99.Def_Scott1982_Proposition62
import Definitions.hex_cc.hex_3b.Def_Scott1982_Factoid32
import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β) (C : InfoSys γ)
open ApproximableMap

theorem Scott1982.InfoSys.uncurry_curryMap (h : ApproximableMap (productSystem A B) C) :
    uncurryMap A B C (curryMap A B C h) = h := by sorry
