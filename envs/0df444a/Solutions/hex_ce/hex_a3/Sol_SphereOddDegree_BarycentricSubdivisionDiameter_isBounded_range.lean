-- Prove2me | solution 1 for SphereOddDegree.BarycentricSubdivisionDiameter.isBounded_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:17.719435+00:00
-- url     : https://prove2.me/submissions/90e009ff-8c62-44b5-82fa-5f9bec011305

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter

set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedSpace ℝ E]
namespace SphereOddDegree.BarycentricSubdivisionDiameter
theorem _root_.solution (n : ℕ) (V : Fin (n + 1) → E) :
    Bornology.IsBounded (Set.range V) :=
  (Set.finite_range V).isBounded
end SphereOddDegree.BarycentricSubdivisionDiameter
