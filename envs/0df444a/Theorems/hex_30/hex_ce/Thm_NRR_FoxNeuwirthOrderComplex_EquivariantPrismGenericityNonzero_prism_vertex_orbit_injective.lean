-- Prove2me | Theorems.hex_30.hex_ce.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_prism_vertex_orbit_injective
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.prism_vertex_orbit_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:29.959192+00:00
-- url     : https://prove2.me/theorems/30cecad7-06cb-5ab3-b9f1-990f8c2d7fe4
-- title:
--   Equivariant Prism Genericity Nonzero: prism vertex orbit injective
-- statement:
--   No two different vertices of one refined prism simplex lie in the same prime orbit.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L423-L458
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L423-L458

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.prism_vertex_orbit_injective
    (hp : Nat.Prime p) (N L : Nat) (q : PrismCell hp N L)
    (g : PrimeSymmetry hp) (i j : Fin (p + 1))
    (h : g • CylinderPoint.ofProd (SubdivisionPrismCharts.vertex hp N L q i) =
      CylinderPoint.ofProd (SubdivisionPrismCharts.vertex hp N L q j)) :
    g = 1 ∧ i = j := by sorry
