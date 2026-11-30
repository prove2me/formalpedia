-- Prove2me | Theorems.hex_3f.hex_2f.Thm_SumsDifferences_pushEntropy_productLaw_pair
-- name    : SumsDifferences.pushEntropy_productLaw_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:41:53.268933+00:00
-- url     : https://prove2.me/theorems/3f2f8962-ceb6-5db1-be83-58742b6b5020
-- title:
--   Sums Differences: push Entropy product Law pair
-- statement:
--   **Additivity of entropy under independence**: on a product law, `H(f, g) = H(f) + H(g)`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean#L87-L112
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ProductLaw.lean#L87-L112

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

theorem SumsDifferences.pushEntropy_productLaw_pair [DecidableEq α] [DecidableEq β] {Ω : Finset ι} {Λ : Finset ν}
    {p : ι → ℝ} {r : ν → ℝ} (hp : ∀ i ∈ Ω, 0 ≤ p i) (hr : ∀ j ∈ Λ, 0 ≤ r j)
    (hpsum : ∑ i ∈ Ω, p i = 1) (hrsum : ∑ j ∈ Λ, r j = 1) (f : ι → α) (g : ν → β) :
    pushEntropy (Ω ×ˢ Λ) (productLaw p r) (fun z => (f z.1, g z.2))
      = pushEntropy Ω p f + pushEntropy Λ r g := by sorry
