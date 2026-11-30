-- Prove2me | solution 1 for MarkovScattering.PhotonExchangeOrders.union_slack_eq_cut_slack_add_shifted_slack
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:24:53.737585+00:00
-- url     : https://prove2.me/submissions/d6574340-77cb-40e2-a206-7ddb4b0428ea

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators Nat

variable {K G : Type*}
variable {ι V : Type*} [DecidableEq ι] [AddCommGroup V]

theorem solution [AddCommGroup K]
    (momentumSq : V → K) (q : ι → V) (p : V) (massSq : K)
    (S T : Finset ι) (hST : Disjoint S T) :
    momentumSq (p - ∑ i ∈ S ∪ T, q i) - massSq =
      (momentumSq (p - ∑ i ∈ S, q i) - massSq) +
        (momentumSq ((p - ∑ i ∈ S, q i) - ∑ i ∈ T, q i) -
          momentumSq (p - ∑ i ∈ S, q i)) := by
  rw [Finset.sum_union hST, sub_add_eq_sub_sub]
  abel
