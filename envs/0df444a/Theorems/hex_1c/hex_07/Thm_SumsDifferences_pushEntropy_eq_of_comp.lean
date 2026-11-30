-- Prove2me | Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp
-- name    : SumsDifferences.pushEntropy_eq_of_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:23:34.791071+00:00
-- url     : https://prove2.me/theorems/1c077acd-70e6-4179-a2e1-95a64792813a
-- title:
--   Sums Differences: push Entropy eq of comp
-- statement:
--   Two random variables that determine each other have the same entropy.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L88-L98
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L88-L98

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}

theorem SumsDifferences.pushEntropy_eq_of_comp [DecidableEq α] [DecidableEq γ] {s : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) {f : ι → α} {g : ι → γ} (ψ : α → γ) (χ : γ → α)
    (h1 : ∀ i ∈ s, ψ (f i) = g i) (h2 : ∀ i ∈ s, χ (g i) = f i) :
    pushEntropy s p f = pushEntropy s p g := by sorry
