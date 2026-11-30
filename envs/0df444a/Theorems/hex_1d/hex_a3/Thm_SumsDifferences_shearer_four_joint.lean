-- Prove2me | Theorems.hex_1d.hex_a3.Thm_SumsDifferences_shearer_four_joint
-- name    : SumsDifferences.shearer_four_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:18:44.534495+00:00
-- url     : https://prove2.me/theorems/1da3f2b8-6294-4860-9772-2d921b733845
-- title:
--   Sums Differences: shearer four joint
-- statement:
--   **Shearer's inequality for the four `3`-subsets of `{1,2,3,4}`, relative to `V`.**
--
--   `3·H(Y₁,Y₂,Y₃,Y₄ | V) ≤ H(Y₁Y₂Y₃|V) + H(Y₁Y₂Y₄|V) + H(Y₁Y₃Y₄|V) + H(Y₂Y₃Y₄|V)`,
--   written out in joint entropies.  The proof is the standard chain-rule telescoping, each step
--   being one instance of `pushEntropy_submodular`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L325-L452
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L325-L452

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
variable {ζ κ : Type*} [DecidableEq ζ] [DecidableEq κ]

theorem SumsDifferences.shearer_four_joint {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (Y₁ Y₂ Y₃ Y₄ : ι → ζ) (V : ι → κ) :
    3 * pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, Y₄ i, V i)) + pushEntropy s p V
      ≤ pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₃ i, V i))
        + pushEntropy s p (fun i => (Y₁ i, Y₂ i, Y₄ i, V i))
        + pushEntropy s p (fun i => (Y₁ i, Y₃ i, Y₄ i, V i))
        + pushEntropy s p (fun i => (Y₂ i, Y₃ i, Y₄ i, V i)) := by sorry
