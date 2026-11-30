-- Prove2me | solution 1 for SphereOddDegree.BarycentricSubdivisionDiameter.contractionFactor_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:58.884824+00:00
-- url     : https://prove2.me/submissions/c759aa66-9135-4bd6-9cb3-6f83b5911dc7

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter

set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
namespace SphereOddDegree.BarycentricSubdivisionDiameter
theorem _root_.solution (n : ℕ) : contractionFactor n < 1 := by
  unfold contractionFactor
  rw [div_lt_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
end SphereOddDegree.BarycentricSubdivisionDiameter
