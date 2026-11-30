-- Prove2me | Theorems.hex_08.hex_5f.Thm_Scott1982_InfoSys_lamForgetFinset_empty
-- name    : Scott1982.InfoSys.lamForgetFinset_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:12.737632+00:00
-- url     : https://prove2.me/theorems/085f79a5-00c5-5a2a-881a-24d6a59860cf
-- title:
--   Info Sys: lam Forget Finset empty
-- statement:
--   The Info Sys construction uses the lam Forget Finset empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L505-L506
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L505-L506

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)

theorem Scott1982.InfoSys.lamForgetFinset_empty : lamForgetFinset A (∅ : Finset (LamToken A)) = ∅ := by sorry
