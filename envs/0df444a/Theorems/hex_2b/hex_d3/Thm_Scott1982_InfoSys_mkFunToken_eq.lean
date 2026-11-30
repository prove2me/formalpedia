-- Prove2me | Theorems.hex_2b.hex_d3.Thm_Scott1982_InfoSys_mkFunToken_eq
-- name    : Scott1982.InfoSys.mkFunToken_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:20:20.0743+00:00
-- url     : https://prove2.me/theorems/2bd36e09-1a17-5527-9082-14335ab1ce87
-- title:
--   Info Sys: mk Fun Token eq
-- statement:
--   The Info Sys construction uses the mk Fun Token eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Theorem72.lean#L49-L51
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Theorem72.lean#L49-L51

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

theorem Scott1982.InfoSys.mkFunToken_eq (p : FunToken A B) :
    mkFunToken A B p.val.1 p.val.2 p.property.1 p.property.2 = p := by sorry
