-- Prove2me | solution 1 for NRR.AffinePositiveRayBoundary.VertexMap.lowerEndpoint_classification
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:33:48.822381+00:00
-- url     : https://prove2.me/submissions/c4fc52c8-0257-4538-b05f-2625d951832f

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
    0 < cofactorDirection hp V (lowerEndpointIndex hp V hregular w) ∧
      lineCoordinate hp V w (lowerParameter hp V hregular w)
          (lowerEndpointIndex hp V hregular w) = 0 ∧
      ∀ j : Fin (p + 1),
        lineCoordinate hp V w (lowerParameter hp V hregular w) j = 0 →
          j = lowerEndpointIndex hp V hregular w :=
  ⟨lowerEndpointIndex_pos hp V hregular w,
    lowerEndpoint_coordinate_eq_zero hp V hregular w,
    lowerEndpoint_unique_zero hp V hregular hcodim w hw⟩
end NRR.AffinePositiveRayBoundary.VertexMap
