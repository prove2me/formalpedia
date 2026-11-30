-- Prove2me | Theorems.hex_14.hex_af.Thm_SumsDifferences_sum_cross_entropy_marginals
-- name    : SumsDifferences.sum_cross_entropy_marginals
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:28:42.997585+00:00
-- url     : https://prove2.me/theorems/14af9151-caee-4847-80b3-ff264ef910b9
-- title:
--   Sums Differences: sum cross entropy marginals
-- statement:
--   The cross entropy of a law of pairs against the product of its marginals splits as the sum
--   of the two marginal entropies.  (This is the equality step hidden inside the proof of
--   `entropy_le_pushEntropy_fst_add_snd`.)
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L104-L158
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyEquality.lean#L104-L158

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

theorem SumsDifferences.sum_cross_entropy_marginals {K : Finset (α × β)} {P : α × β → ℝ}
    (hP : ∀ z ∈ K, 0 ≤ P z) :
    ∑ z ∈ K, -(P z *
        Real.log (pushWeight K P Prod.fst z.1 * pushWeight K P Prod.snd z.2))
      = pushEntropy K P Prod.fst + pushEntropy K P Prod.snd := by sorry
