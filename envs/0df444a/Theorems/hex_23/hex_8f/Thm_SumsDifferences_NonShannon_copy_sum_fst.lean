-- Prove2me | Theorems.hex_23.hex_8f.Thm_SumsDifferences_NonShannon_copy_sum_fst
-- name    : SumsDifferences.NonShannon.copy_sum_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:42:42.703128+00:00
-- url     : https://prove2.me/theorems/238f4c42-8d32-41ab-be79-ee4e47a87f15
-- title:
--   Non Shannon: copy sum fst
-- statement:
--   **First marginal of the copy.**
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L70-L92
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CopyLemma.lean#L70-L92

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

theorem SumsDifferences.NonShannon.copy_sum_fst {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (K : ι → κ)
    (φ : ι → ℝ) :
    ∑ q ∈ copySet s K, copyW s p K q * φ q.1 = ∑ i ∈ s, p i * φ i := by sorry
