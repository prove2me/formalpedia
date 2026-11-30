-- Prove2me | Theorems.hex_42.hex_3b.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_refined_chart_injective
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.refined_chart_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:55.140072+00:00
-- url     : https://prove2.me/theorems/423b1ded-159b-5546-954c-6d365580e696
-- title:
--   Equivariant Prism Genericity Nonzero: refined chart injective
-- statement:
--   A refined spatial chart is injective.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L105-L123
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L105-L123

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.refined_chart_injective
    (hp : Nat.Prime p) (N : Nat) (q : RefinedAffineMap.TopCell hp N) :
    Function.Injective (RefinedAffineMap.chart hp N q) := by sorry
