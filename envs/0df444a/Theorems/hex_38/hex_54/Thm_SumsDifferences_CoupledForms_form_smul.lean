-- Prove2me | Theorems.hex_38.hex_54.Thm_SumsDifferences_CoupledForms_form_smul
-- name    : SumsDifferences.CoupledForms.form_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:17:17.588002+00:00
-- url     : https://prove2.me/theorems/38542ac0-79f3-4b9a-9b41-a8c2aeb25db9
-- title:
--   Coupled Forms: form smul
-- statement:
--   The Coupled Forms construction uses the form smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L59-L60
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L59-L60

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_eb.hex_81.Def_SumDifference_CoupledEntropyCore
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [DecidableEq G]

theorem SumsDifferences.CoupledForms.form_smul (a : ℤ) (c : V4) (q : (G × G) × (G × G)) : form (a • c) q = a • form c q := by sorry
