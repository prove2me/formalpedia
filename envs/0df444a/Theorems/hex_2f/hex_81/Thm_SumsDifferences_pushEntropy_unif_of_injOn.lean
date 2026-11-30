-- Prove2me | Theorems.hex_2f.hex_81.Thm_SumsDifferences_pushEntropy_unif_of_injOn
-- name    : SumsDifferences.pushEntropy_unif_of_injOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:11:34.725453+00:00
-- url     : https://prove2.me/theorems/2f819f57-9cdf-488c-aceb-25e43bd9cfd7
-- title:
--   Sums Differences: push Entropy unif of inj On
-- statement:
--   An injective random variable under the uniform law has the full entropy `log #s`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L169-L181
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L169-L181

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

theorem SumsDifferences.pushEntropy_unif_of_injOn {s : Finset ι} {f : ι → α} (hinj : Set.InjOn f s) :
    pushEntropy s (fun _ => (#s : ℝ)⁻¹) f = Real.log #s := by sorry
