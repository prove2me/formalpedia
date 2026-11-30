-- Prove2me | Theorems.hex_24.hex_4b.Thm_SumsDifferences_CoupledForms_lookup_zip_eq
-- name    : SumsDifferences.CoupledForms.lookup_zip_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:45:06.775413+00:00
-- url     : https://prove2.me/theorems/244bcb6f-f7aa-4826-b275-b497f2c762fb
-- title:
--   Coupled Forms: lookup zip eq
-- statement:
--   The Coupled Forms construction uses the lookup zip eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsPairs.lean#L27-L37
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/LinearFormsPairs.lean#L27-L37

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Definitions.hex_35.hex_37.Def_SumDifference_LinearFormsPairs
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.CoupledForms
open NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [DecidableEq G]

theorem SumsDifferences.CoupledForms.lookup_zip_eq {α β : Type*} [DecidableEq α] [Zero β] (L : List α) (g : α → β) {j : α}
    (hj : j ∈ L) : ((L.zip (L.map g)).lookup j).getD 0 = g j := by sorry
