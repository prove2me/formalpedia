-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity.horizontalPositiveRayCodimTwoSafe_replaceMovable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:08:21.175161+00:00
-- url     : https://prove2.me/submissions/65ad1589-757f-447a-95e7-c6d2db603449

import Definitions.hex_d7.hex_56.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarStokes
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin
import Definitions.hex_08.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarGenericity
import Theorems.hex_76.hex_e7.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RelativeGenericity_affineValue_replaceMovable_eq_of_purelyHorizontalCodimTwo

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open FoxNeuwirthOrderComplex
open MvPolynomial
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open EquivariantPrismGenericPerturbation
variable {p : Nat}
variable {N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
theorem _root_.solution
    (base : Assignment hp C) (move : MovableParameter hp C → Real)
    (hbase : HorizontalPositiveRayCodimTwoSafe hp C base) :
    HorizontalPositiveRayCodimTwoSafe hp C (replaceMovable hp C base move) := by
  intro q w i j hij hdev hmean hpure hzeros
  have hvalue := affineValue_replaceMovable_eq_of_purelyHorizontalCodimTwo
    hp C base move q w i j hij hzeros hpure
  apply hbase q w i j hij
  · intro r
    rw [← hvalue]
    exact hdev r
  · rw [← hvalue]
    exact hmean
  · exact hpure
  · exact hzeros
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RelativeGenericity
