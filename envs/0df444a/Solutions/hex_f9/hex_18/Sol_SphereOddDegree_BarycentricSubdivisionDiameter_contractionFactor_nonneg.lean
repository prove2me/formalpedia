-- Prove2me | solution 1 for SphereOddDegree.BarycentricSubdivisionDiameter.contractionFactor_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:32:46.919946+00:00
-- url     : https://prove2.me/submissions/c5317dfa-36c8-4ecf-a2c9-d4df06154e97

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter

set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
namespace SphereOddDegree.BarycentricSubdivisionDiameter
theorem _root_.solution (n : ℕ) : 0 ≤ contractionFactor n := by
  unfold contractionFactor
  positivity
end SphereOddDegree.BarycentricSubdivisionDiameter
