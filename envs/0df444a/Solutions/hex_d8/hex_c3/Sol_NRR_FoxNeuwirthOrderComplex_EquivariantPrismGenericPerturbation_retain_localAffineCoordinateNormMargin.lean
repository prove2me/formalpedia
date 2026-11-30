-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.retain_localAffineCoordinateNormMargin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:07.065373+00:00
-- url     : https://prove2.me/submissions/8147d19e-ca21-4f6f-8e00-aaae3df6515b

import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Theorems.hex_98.hex_31.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_affineValue_coordinate_sub_abs_le_of_assignmentClose

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open MvPolynomial Polynomial
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
open AffinePositiveRayBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericityNonzero
open SubdivisionPrismCharts
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat)
    (a' a : Assignment hp N L) {m eps : Real}
    (hmargin : LocalAffineCoordinateNormMargin hp N L a m)
    (hclose : AssignmentClose a' a eps) :
    LocalAffineCoordinateNormMargin hp N L a' (m - eps) := by
  intro q w
  obtain ⟨j, hj⟩ := hmargin q w
  refine ⟨j, ?_⟩
  have hdiff := affineValue_coordinate_sub_abs_le_of_assignmentClose
    hp N L a' a hclose q w j
  have htriangle :
      |VertexMap.affineValue (localVertexMap hp N L a q) w j| ≤
        |VertexMap.affineValue (localVertexMap hp N L a' q) w j -
          VertexMap.affineValue (localVertexMap hp N L a q) w j| +
        |VertexMap.affineValue (localVertexMap hp N L a' q) w j| := by
    calc
      |VertexMap.affineValue (localVertexMap hp N L a q) w j| =
          |-(VertexMap.affineValue (localVertexMap hp N L a' q) w j -
              VertexMap.affineValue (localVertexMap hp N L a q) w j) +
            VertexMap.affineValue (localVertexMap hp N L a' q) w j| := by
              congr 1
              ring
      _ ≤ |-(VertexMap.affineValue (localVertexMap hp N L a' q) w j -
              VertexMap.affineValue (localVertexMap hp N L a q) w j)| +
            |VertexMap.affineValue (localVertexMap hp N L a' q) w j| :=
          abs_add_le _ _
      _ = |VertexMap.affineValue (localVertexMap hp N L a' q) w j -
              VertexMap.affineValue (localVertexMap hp N L a q) w j| +
            |VertexMap.affineValue (localVertexMap hp N L a' q) w j| := by
          rw [abs_neg]
  linarith
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
