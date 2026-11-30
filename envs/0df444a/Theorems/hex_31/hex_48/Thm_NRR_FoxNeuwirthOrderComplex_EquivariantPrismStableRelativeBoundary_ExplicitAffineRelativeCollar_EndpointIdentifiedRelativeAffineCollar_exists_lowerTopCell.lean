-- Prove2me | Theorems.hex_31.hex_48.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_EndpointIdentifiedRelativeAffineCollar_exists_lowerTopCell
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.EndpointIdentifiedRelativeAffineCollar.exists_lowerTopCell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:27:49.096658+00:00
-- url     : https://prove2.me/theorems/314830f6-7b8d-5ac4-9897-379c1de6a20b
-- title:
--   Endpoint Identified Relative Affine Collar: exists lower Top Cell
-- statement:
--   Every lower horizontal quotient facet is represented by at least one level-`N₀` refined orbit
--   cell.  Uniqueness is intentionally not required; the endpoint chain pairing collects repeated
--   geometric representatives with their signed coefficients.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollar.lean#L317-L320
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollar.lean#L317-L320

import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
open Geometry
open FoxNeuwirthOrderComplex
open MvPolynomial
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open AffinePositiveRayBoundary
variable {p : Nat}
attribute [instance]
  RelativeAffineCellSystem.instCellFintype
  RelativeAffineCellSystem.instCellDecidableEq
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.EndpointIdentifiedRelativeAffineCollar
variable {N₀ N₁ M L : Nat}
variable (C : EndpointIdentifiedRelativeAffineCollar hp N₀ N₁ M L)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.EndpointIdentifiedRelativeAffineCollar.exists_lowerTopCell
    (s : C.cells.Facet) (hs : C.cells.IsLowerFacet s) :
    ∃ q : RefinedAffineMap.TopCell hp N₀, C.lowerFacet q = s := by sorry
