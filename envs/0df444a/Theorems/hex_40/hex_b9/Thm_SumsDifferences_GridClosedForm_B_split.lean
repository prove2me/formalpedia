-- Prove2me | Theorems.hex_40.hex_b9.Thm_SumsDifferences_GridClosedForm_B_split
-- name    : SumsDifferences.GridClosedForm.B_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:24:59.499806+00:00
-- url     : https://prove2.me/theorems/40b9c064-2404-4b15-af74-07fd5aa5aeb1
-- title:
--   Grid Closed Form: B split
-- statement:
--   The Grid Closed Form construction uses the B split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L49-L53
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean#L49-L53

module
public import Mathlib
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
set_option autoImplicit true
@[expose] public section
public section
open Real
open SumsDifferences
open SumsDifferences.GridClosedForm

theorem SumsDifferences.GridClosedForm.B_split (m k : ℕ) : B m k = B m (k + 1) + B (m + 1) k := by sorry
