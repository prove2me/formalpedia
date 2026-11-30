-- Prove2me | Theorems.hex_14.hex_62.Thm_SumsDifferences_pushEntropy_le_log_card
-- name    : SumsDifferences.pushEntropy_le_log_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:25:46.448326+00:00
-- url     : https://prove2.me/theorems/146222d2-bb4a-41b1-8262-e35b8a861bff
-- title:
--   Sums Differences: push Entropy le log card
-- statement:
--   **Maximum entropy for a random variable.**  If `f` takes its values in `t`, then the entropy
--   of the law of `f` is at most `log #t`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean#L100-L116
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean#L100-L116

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α : Type*}

theorem SumsDifferences.pushEntropy_le_log_card [DecidableEq α] {s : Finset ι} {p : ι → ℝ} {f : ι → α}
    {t : Finset α} (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (hf : ∀ i ∈ s, f i ∈ t) : pushEntropy s p f ≤ Real.log #t := by sorry
