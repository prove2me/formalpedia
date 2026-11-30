-- Prove2me | Theorems.hex_43.hex_7e.Thm_SumsDifferences_CoupledForms_pw_nonneg
-- name    : SumsDifferences.CoupledForms.pw_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:44:58.225803+00:00
-- url     : https://prove2.me/theorems/437ef257-4300-4f01-9f2b-f39e2e04cccc
-- title:
--   Coupled Forms: pw nonneg
-- statement:
--   The Coupled Forms construction uses the pw nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L88-L89
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L88-L89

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
omit [AddCommGroup G] [DecidableEq G]

theorem SumsDifferences.CoupledForms.pw_nonneg (Γ : Finset (G × G)) : ∀ q ∈ Γ ×ˢ Γ, 0 ≤ pw Γ q := by sorry
