-- Prove2me | Theorems.hex_26.hex_ba.Thm_SumsDifferences_NonShannon_pushWeight_eq_sum_ite
-- name    : SumsDifferences.NonShannon.pushWeight_eq_sum_ite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:42:41.425093+00:00
-- url     : https://prove2.me/theorems/26baed10-883c-5ecd-bb56-57a39b3bb969
-- title:
--   Non Shannon: push Weight eq sum ite
-- statement:
--   The key weight is the sum of the weights with the same key.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L63-L67
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L63-L67

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]

theorem SumsDifferences.NonShannon.pushWeight_eq_sum_ite {s : Finset ι} {p : ι → ℝ} {γ : Type*} [DecidableEq γ]
    (F : ι → γ) (a : γ) : pushWeight s p F a = ∑ j ∈ s, p j * (if F j = a then 1 else 0) := by sorry
