-- Prove2me | Theorems.hex_0e.hex_cf.Thm_SumsDifferences_productLaw_nonneg
-- name    : SumsDifferences.productLaw_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:41:53.28129+00:00
-- url     : https://prove2.me/theorems/0ecfd16f-0c44-4b3d-913f-8f3cb97d8d92
-- title:
--   Sums Differences: product Law nonneg
-- statement:
--   The Sums Differences construction uses the product Law nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean#L31-L36
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean#L31-L36

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι ν α β γ : Type*}

theorem SumsDifferences.productLaw_nonneg {p : ι → ℝ} {r : ν → ℝ} {Ω : Finset ι} {Λ : Finset ν}
    (hp : ∀ i ∈ Ω, 0 ≤ p i) (hr : ∀ j ∈ Λ, 0 ≤ r j) :
    ∀ z ∈ Ω ×ˢ Λ, 0 ≤ productLaw p r z := by sorry
