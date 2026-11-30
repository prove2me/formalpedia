-- Prove2me | Theorems.hex_47.hex_b9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_codimTwoWitnessTarget_vertex
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.codimTwoWitnessTarget_vertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:05.665937+00:00
-- url     : https://prove2.me/theorems/47b9b976-6c99-5891-bd7a-72932b8329ef
-- title:
--   Equivariant Prism Genericity Nonzero: codim Two Witness Target vertex
-- statement:
--   Values of the codimension-two witness on retained vertices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L671-L687
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L671-L687

import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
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
open MvPolynomial
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open SubdivisionPrismCharts
open AffinePositiveRayBoundary
open ReferenceAffineOrbitCount
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.codimTwoWitnessTarget_vertex
    (hp : Nat.Prime p) (f : CodimTwoFace p)
    (i : Fin (p - 1)) (j : Fin p) :
    codimTwoWitnessTarget hp f (codimTwoVertex hp f i) j =
      if j = coordinateLabel hp i then 1 else 0 := by sorry
