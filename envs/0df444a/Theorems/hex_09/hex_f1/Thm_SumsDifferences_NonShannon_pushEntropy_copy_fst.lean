-- Prove2me | Theorems.hex_09.hex_f1.Thm_SumsDifferences_NonShannon_pushEntropy_copy_fst
-- name    : SumsDifferences.NonShannon.pushEntropy_copy_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:19:33.827822+00:00
-- url     : https://prove2.me/theorems/09f14f2a-114d-4729-9d1c-9e05dfc77157
-- title:
--   Non Shannon: push Entropy copy fst
-- statement:
--   Random variables of the first coordinate keep their entropy.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L129-L138
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L129-L138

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

theorem SumsDifferences.NonShannon.pushEntropy_copy_fst {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (K : ι → κ)
    [DecidableEq α] (F : ι → α) :
    pushEntropy (copySet s K) (copyW s p K) (fun q => F q.1) = pushEntropy s p F := by sorry
