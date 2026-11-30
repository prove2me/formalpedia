-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.finite_sum_cancel_of_fixedPointFree_involution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:01.167121+00:00
-- url     : https://prove2.me/submissions/9e97493b-5a3a-4f67-b0e6-f09d16307247

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation

set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    {α M : Type} [Fintype α] [DecidableEq α] [AddCommGroup M]
    (ι : α → α) (hιι : Function.Involutive ι) (hneq : ∀ a, ι a ≠ a)
    (f : α → M) (hpair : ∀ a, f (ι a) = - f a) :
    (∑ a : α, f a) = 0 := by
  classical
  -- Mathlib's non-dependent involution cancellation lemma.
  -- Its result is phrased as a sum over membership in a finset; with `univ`
  -- this is exactly the ordinary Fintype sum.
  have hmain : (∑ a ∈ (Finset.univ : Finset α), f a) = 0 := by
    simpa using
      (Finset.sum_ninvolution
        (s := (Finset.univ : Finset α))
        (f := f)
        (g := ι)
        (hg₁ := by
          intro a
          rw [hpair a]
          exact add_neg_cancel (f a))
        (hg₂ := by
          intro a _ha
          exact hneq a)
        (g_mem := by
          intro a
          simp)
        (hg₃ := by
          intro a
          exact hιι a))
  simpa using hmain
end SphereOddDegree.AffineBarycentricSubdivision
