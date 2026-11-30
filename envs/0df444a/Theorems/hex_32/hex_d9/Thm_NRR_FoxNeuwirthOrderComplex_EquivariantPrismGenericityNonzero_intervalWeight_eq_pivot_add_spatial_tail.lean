-- Prove2me | Theorems.hex_32.hex_d9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_intervalWeight_eq_pivot_add_spatial_tail
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.intervalWeight_eq_pivot_add_spatial_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:39.027374+00:00
-- url     : https://prove2.me/theorems/32d9c0ac-dd1a-530a-b27c-a2daf97bba94
-- title:
--   Equivariant Prism Genericity Nonzero: interval Weight eq pivot add spatial tail
-- statement:
--   The interval coordinate splits into the upper pivot coordinate and the spatial tail.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L241-L275
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L241-L275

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.intervalWeight_eq_pivot_add_spatial_tail
    (hp : Nat.Prime p) (k : Fin p) (w : StandardSimplex p) :
    intervalWeight k w =
      w ⟨k.1 + 1, by have := k.2; omega⟩ +
        ∑ i : Fin p, if k.1 < i.1 then
          spatialPoint hp k w (spatialIndex hp i) else 0 := by sorry
