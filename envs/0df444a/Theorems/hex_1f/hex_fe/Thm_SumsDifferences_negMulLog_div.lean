-- Prove2me | Theorems.hex_1f.hex_fe.Thm_SumsDifferences_negMulLog_div
-- name    : SumsDifferences.negMulLog_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:13.11766+00:00
-- url     : https://prove2.me/theorems/1ffe27b9-1476-4bf2-bf09-5e83f420b3c7
-- title:
--   Sums Differences: neg Mul Log div
-- statement:
--   `negMulLog` of a ratio of positive reals.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L185-L188
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L185-L188

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
omit [DecidableEq κ]

theorem SumsDifferences.negMulLog_div {k n : ℝ} (hk : 0 < k) (hn : 0 < n) :
    Real.negMulLog (k / n) = (k / n) * (Real.log n - Real.log k) := by sorry
