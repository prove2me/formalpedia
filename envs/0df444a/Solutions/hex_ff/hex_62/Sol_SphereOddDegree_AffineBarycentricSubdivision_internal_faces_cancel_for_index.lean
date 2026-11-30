-- Prove2me | solution 1 for SphereOddDegree.AffineBarycentricSubdivision.internal_faces_cancel_for_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:57.760725+00:00
-- url     : https://prove2.me/submissions/b01e3d3a-323e-438a-9028-08ba99130bfe

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Theorems.hex_de.hex_69.Thm_SphereOddDegree_AffineBarycentricSubdivision_finite_sum_cancel_of_fixedPointFree_involution

set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree.AffineBarycentricSubdivision
theorem _root_.solution
    {α M : Type} [Fintype α] [DecidableEq α] [AddCommGroup M]
    (ι : α → α) (hιι : Function.Involutive ι) (hneq : ∀ a, ι a ≠ a)
    (T : α → M) (hT : ∀ a, T (ι a) = - T a) :
    (∑ a : α, T a) = 0 :=
  finite_sum_cancel_of_fixedPointFree_involution ι hιι hneq T hT
end SphereOddDegree.AffineBarycentricSubdivision
