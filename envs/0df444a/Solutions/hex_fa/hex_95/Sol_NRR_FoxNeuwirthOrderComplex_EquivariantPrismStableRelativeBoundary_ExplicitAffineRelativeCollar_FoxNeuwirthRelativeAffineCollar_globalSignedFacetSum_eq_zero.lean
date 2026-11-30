-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.FoxNeuwirthRelativeAffineCollar.globalSignedFacetSum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:18.277716+00:00
-- url     : https://prove2.me/submissions/cbd85e4a-04fe-4478-9b85-c8cedd957e86

import Definitions.hex_17.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollar
import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_c7.hex_8e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RegularApproximationStability
import Mathlib.LinearAlgebra.Matrix.Reindex
import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Theorems.hex_59.hex_f9.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_FoxNeuwirthRelativeAffineCollar_globalSignedFacetSum_eq_zero_of_localPositiveRayStokes
import Theorems.hex_00.hex_10.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_FoxNeuwirthRelativeAffineCollar_localPositiveRayStokes_of_generalPosition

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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.FoxNeuwirthRelativeAffineCollar
variable (hp : Nat.Prime p)
variable (C : FoxNeuwirthRelativeAffineCollar hp N₀ N₁ M L)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.FoxNeuwirthRelativeAffineCollar
theorem _root_.solution
    (a : Assignment hp C.cells)
    (hgp : ∀ q : C.cells.Cell,
      GeneralPosition hp (localVertexMap hp C.cells a q)) :
    C.globalSignedFacetSum hp a = 0 :=
  C.globalSignedFacetSum_eq_zero_of_localPositiveRayStokes hp a
    (C.localPositiveRayStokes_of_generalPosition hp a hgp)
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.FoxNeuwirthRelativeAffineCollar
