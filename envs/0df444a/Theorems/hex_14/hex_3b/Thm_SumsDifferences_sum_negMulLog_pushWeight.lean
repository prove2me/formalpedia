-- Prove2me | Theorems.hex_14.hex_3b.Thm_SumsDifferences_sum_negMulLog_pushWeight
-- name    : SumsDifferences.sum_negMulLog_pushWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:23:56.621894+00:00
-- url     : https://prove2.me/theorems/143b4ddc-37a9-45b1-a2d7-6a9390236986
-- title:
--   Sums Differences: sum neg Mul Log push Weight
-- statement:
--   The cross-entropy of a law against the law of one of its random variables is the entropy of
--   that random variable.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L45-L60
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L45-L60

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

theorem SumsDifferences.sum_negMulLog_pushWeight [DecidableEq δ] (s : Finset ι) (p : ι → ℝ) (φ : ι → δ) :
    ∑ i ∈ s, -(p i * Real.log (pushWeight s p φ (φ i))) = pushEntropy s p φ := by sorry
