-- Prove2me | Theorems.hex_0f.hex_32.Thm_SumsDifferences_condEntropy_pair_le
-- name    : SumsDifferences.condEntropy_pair_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:38.878388+00:00
-- url     : https://prove2.me/theorems/0f32f6e6-f800-5785-b416-26bc8743d633
-- title:
--   Sums Differences: cond Entropy pair le
-- statement:
--   **Conditioning on more reduces entropy**: `H(f | g, h) ≤ H(f | g)`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L305-L310
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L305-L310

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
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem SumsDifferences.condEntropy_pair_le {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (f : ι → α) (g : ι → β) (h : ι → γ) :
    condEntropy s p f (fun i => (g i, h i)) ≤ condEntropy s p f g := by sorry
