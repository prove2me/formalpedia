-- Prove2me | Theorems.hex_26.hex_61.Thm_SumsDifferences_NonShannon_pushWeight_pos_of_pos
-- name    : SumsDifferences.NonShannon.pushWeight_pos_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:49:34.587707+00:00
-- url     : https://prove2.me/theorems/2661bb3f-46c0-4a31-9ec0-dba4eca3ba70
-- title:
--   Non Shannon: push Weight pos of pos
-- statement:
--   A point of positive mass has positive key weight.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L53-L60
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L53-L60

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

theorem SumsDifferences.NonShannon.pushWeight_pos_of_pos {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    {γ : Type*} [DecidableEq γ] (F : ι → γ) {i : ι} (hi : i ∈ s) (hpi : 0 < p i) :
    0 < pushWeight s p F (F i) := by sorry
