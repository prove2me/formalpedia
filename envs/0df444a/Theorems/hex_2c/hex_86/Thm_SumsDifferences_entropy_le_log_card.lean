-- Prove2me | Theorems.hex_2c.hex_86.Thm_SumsDifferences_entropy_le_log_card
-- name    : SumsDifferences.entropy_le_log_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:25:27.925256+00:00
-- url     : https://prove2.me/theorems/2c86cbe1-022d-5660-8e57-f3c8a96492f6
-- title:
--   Sums Differences: entropy le log card
-- statement:
--   **Maximum entropy.**  A law on a finite set has entropy at most the logarithm of the size of
--   the set.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean#L80-L96
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/FinEntropy.lean#L80-L96

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α : Type*}

theorem SumsDifferences.entropy_le_log_card {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) : entropy s p ≤ Real.log #s := by sorry
