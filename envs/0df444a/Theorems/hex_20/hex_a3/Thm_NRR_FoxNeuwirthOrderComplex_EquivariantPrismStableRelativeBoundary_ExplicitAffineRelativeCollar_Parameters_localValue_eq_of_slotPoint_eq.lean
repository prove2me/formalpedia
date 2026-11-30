-- Prove2me | Theorems.hex_20.hex_a3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_Parameters_localValue_eq_of_slotPoint_eq
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.Parameters.localValue_eq_of_slotPoint_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:26:19.352437+00:00
-- url     : https://prove2.me/theorems/20a31779-00ab-574a-8a47-95ba3543935c
-- title:
--   Parameters: local Value eq of slot Point eq
-- statement:
--   Local values agree whenever two local slots represent the same geometric point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollar.lean#L688-L693
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ExplicitAffineRelativeCollar.lean#L688-L693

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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.Parameters
variable {N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.Parameters.localValue_eq_of_slotPoint_eq
    (a : Assignment hp C) {s t : C.VertexSlot}
    (h : C.slotPoint s = C.slotPoint t) :
    vectorValue hp C a (sampleVertex hp C s) =
      vectorValue hp C a (sampleVertex hp C t) := by sorry
