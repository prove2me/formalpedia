-- Prove2me | Theorems.hex_04.hex_67.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_unsignedFacetIndex_eq_refinedLocalIndex
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.unsignedFacetIndex_eq_refinedLocalIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:48.091415+00:00
-- url     : https://prove2.me/theorems/0467d7e1-12ad-5434-a5af-ea2db4a50d10
-- title:
--   Explicit Affine Relative Collar: unsigned Facet Index eq refined Local Index
-- statement:
--   An ordered affine facet with the same vertex values and affine interpolation as a refined
--   Fox--Neuwirth top cell has exactly that cell's unsigned positive-ray index.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L364-L400
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollarStokes.lean#L364-L400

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.unsignedFacetIndex_eq_refinedLocalIndex
    (hp : Nat.Prime p)
    (V : VertexMap p) (k : Fin (p + 1))
    (N : Nat) (F : RefinedAffineMap.ContinuousCoordinateMap p)
    (q : RefinedAffineMap.TopCell hp N)
    (hvertex : ∀ i : Fin p,
      facetValue V k i = RefinedAffineMap.vertexValue hp N F q (refinedVertexIndex hp i))
    (haffine : ∀ w : StandardSimplex (p - 1),
      facetAffineValue V k w = RefinedAffineMap.value hp N F q w) :
    unsignedFacetIndex hp V k = RefinedAffineMap.localIndex hp N F q := by sorry
