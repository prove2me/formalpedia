-- Prove2me | Theorems.hex_2a.hex_73.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_localRealizingAssignment_apply
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.localRealizingAssignment_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:49.912639+00:00
-- url     : https://prove2.me/theorems/2a7342e4-6619-532f-8b7a-54747054c879
-- title:
--   Equivariant Prism Genericity Nonzero: local Realizing Assignment apply
-- statement:
--   The local realizing assignment takes the prescribed scalar values.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L505-L522
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L505-L522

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.localRealizingAssignment_apply
    (hp : Nat.Prime p) (N L : Nat) (q : PrismCell hp N L)
    (target : Fin (p + 1) → Fin p → Real)
    (i : Fin (p + 1)) (j : Fin p) :
    localRealizingAssignment hp N L q target
        (localParameter hp N L q i j) = target i j := by sorry
