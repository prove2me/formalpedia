-- Prove2me | Theorems.hex_39.hex_8a.Thm_SumsDifferences_pushEntropy_image
-- name    : SumsDifferences.pushEntropy_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:39.130658+00:00
-- url     : https://prove2.me/theorems/398a5fd3-2f95-4594-bd29-e9882accdfc0
-- title:
--   Sums Differences: push Entropy image
-- statement:
--   **Transport along an injection.**  Relabelling the index set injectively does not change the
--   entropy of a random variable.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L49-L54
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L49-L54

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

theorem SumsDifferences.pushEntropy_image {s : Finset ι} {φ : ι → κ} (hinj : Set.InjOn φ s) (p : κ → ℝ)
    (f : κ → α) :
    pushEntropy (s.image φ) p f = pushEntropy s (fun i => p (φ i)) (fun i => f (φ i)) := by sorry
