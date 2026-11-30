-- Prove2me | Theorems.hex_1f.hex_60.Thm_Scott1982_InfoSys_constOp_uncurry
-- name    : Scott1982.InfoSys.constOp_uncurry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:21:46.880135+00:00
-- url     : https://prove2.me/theorems/1f604ca7-66f6-59bb-afeb-f0697097af1c
-- title:
--   Info Sys: const Op uncurry
-- statement:
--   The Info Sys construction uses the const Op uncurry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid76.lean#L67-L68
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid76.lean#L67-L68

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d0.hex_31.Def_Scott1982_Factoid76
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open ApproximableMap
set_option linter.unusedSectionVars false
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β) (C : InfoSys γ)

theorem Scott1982.InfoSys.constOp_uncurry : uncurryMap B A B (constOp A B) = fstMap B A := by sorry
