-- Prove2me | Theorems.hex_30.hex_66.Thm_SumsDifferences_eq_mul_of_entropy_eq_of_pair
-- name    : SumsDifferences.eq_mul_of_entropy_eq_of_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:33.519562+00:00
-- url     : https://prove2.me/theorems/3066df47-a77a-461d-a80e-35cb6b53864c
-- title:
--   Sums Differences: eq mul of entropy eq of pair
-- statement:
--   **Equality case of subadditivity, abstract form.**  If a law on a finite set of pairs has
--   entropy equal to the sum of its marginal entropies, then it *is* the product of its
--   marginals.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L163-L197
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L163-L197

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α β γ : Type*}
variable [DecidableEq α] [DecidableEq β]

theorem SumsDifferences.eq_mul_of_entropy_eq_of_pair {K : Finset (α × β)} {P : α × β → ℝ}
    (hP : ∀ z ∈ K, 0 ≤ P z) (hsum : ∑ z ∈ K, P z = 1)
    (heq : entropy K P = pushEntropy K P Prod.fst + pushEntropy K P Prod.snd) :
    ∀ z ∈ K, pushWeight K P Prod.fst z.1 * pushWeight K P Prod.snd z.2 = P z := by sorry
