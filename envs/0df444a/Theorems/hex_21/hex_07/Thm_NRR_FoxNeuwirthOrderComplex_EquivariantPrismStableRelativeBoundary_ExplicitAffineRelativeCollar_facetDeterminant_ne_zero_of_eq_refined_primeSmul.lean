-- Prove2me | Theorems.hex_21.hex_07.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_facetDeterminant_ne_zero_of_eq_refined_primeSmul
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.facetDeterminant_ne_zero_of_eq_refined_primeSmul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:52:01.50565+00:00
-- url     : https://prove2.me/theorems/2107b5c8-d0a6-5045-8e20-5f14e06b49ae
-- title:
--   Explicit Affine Relative Collar: facet Determinant ne zero of eq refined prime Smul
-- statement:
--   A simultaneous prime relabelling of a regular endpoint facet still has nonzero
--   determinant.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L341-L360
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L341-L360

import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
import Mathlib.LinearAlgebra.Matrix.Reindex
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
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
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGlobalCancellation
open Parameters
open Polynomials
variable {p : Nat}
variable {N₀ N₁ M L : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.facetDeterminant_ne_zero_of_eq_refined_primeSmul
    (hp : Nat.Prime p)
    (V : VertexMap p) (k : Fin (p + 1))
    (N : Nat) (F : RefinedAffineMap.ContinuousCoordinateMap p)
    (q : RefinedAffineMap.TopCell hp N)
    (g : PrimeSymmetry hp)
    (hvertex : ∀ i : Fin p,
      facetValue V k i = g • RefinedAffineMap.vertexValue hp N F q (refinedVertexIndex hp i))
    (hregular : RefinedAffineMap.determinant hp N F q ≠ 0) :
    facetDeterminant hp V k ≠ 0 := by sorry
