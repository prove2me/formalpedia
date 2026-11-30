-- Prove2me | solution 1 for NRR.AffinePositiveRayBoundary.VertexMap.lowerParameter_lt_upperParameter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:33:47.601576+00:00
-- url     : https://prove2.me/submissions/5a7ecc87-0448-4e40-9ccc-8d2094aa2151

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Tuple.Basic
import Definitions.hex_42.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePositiveRayBoundary

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open NRR.AffinePositiveRayBoundary
variable {p : Nat}
open NRR.AffinePositiveRayBoundary.VertexMap
namespace NRR.AffinePositiveRayBoundary.VertexMap
theorem _root_.solution
    (hp : Nat.Prime p) (V : VertexMap p)
    (hregular : FacetRegular hp V)
    (hcodim : AvoidsCodimTwoDeviationZero hp V)
    (w : StandardSimplex p)
    (hw : ∀ q : Fin (p - 1), deviation hp (affineValue V w) q = 0) :
    lowerParameter hp V hregular w < upperParameter hp V hregular w := by
  apply lt_of_le_of_ne (lowerParameter_le_upperParameter hp V hregular w)
  intro heq
  have hz : lineCoordinate hp V w (lowerParameter hp V hregular w)
      (upperEndpointIndex hp V hregular w) = 0 := by
    rw [heq]
    exact upperEndpoint_coordinate_eq_zero hp V hregular w
  have hindices : upperEndpointIndex hp V hregular w =
      lowerEndpointIndex hp V hregular w :=
    lowerEndpoint_unique_zero hp V hregular hcodim w hw _ hz
  have hpos := lowerEndpointIndex_pos hp V hregular w
  have hneg := upperEndpointIndex_neg hp V hregular w
  rw [hindices] at hneg
  linarith
end NRR.AffinePositiveRayBoundary.VertexMap
