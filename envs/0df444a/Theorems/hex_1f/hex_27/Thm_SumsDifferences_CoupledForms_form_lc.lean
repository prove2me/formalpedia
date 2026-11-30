-- Prove2me | Theorems.hex_1f.hex_27.Thm_SumsDifferences_CoupledForms_form_lc
-- name    : SumsDifferences.CoupledForms.form_lc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:33:22.15595+00:00
-- url     : https://prove2.me/theorems/1f27da96-59fb-49ba-9970-0badae0decc4
-- title:
--   Coupled Forms: form lc
-- statement:
--   The Coupled Forms construction uses the form lc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L72-L81
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsEntropy.lean#L72-L81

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

theorem SumsDifferences.CoupledForms.form_lc (m : List ℤ) (l : List V4) (q : (G × G) × (G × G)) :
    form (lc m l) q = lcv m (l.map fun c => form c q) := by sorry
