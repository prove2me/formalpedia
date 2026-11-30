-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase.vectorParameterEquiv_apply_val
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:42:53.776211+00:00
-- url     : https://prove2.me/submissions/91df9529-0c6e-4038-b383-381d7e5afcbf

import Definitions.hex_72.hex_67.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSelectedVectorBlock
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Logic.Equiv.Set
import Definitions.hex_14.hex_3c.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCanonicalCoordinateSplit

set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open Parameters
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase
theorem _root_.solution
    (κ : MixedFaceCase hp C) (j : Fin p) :
    ((κ.vectorParameterEquiv hp C j : κ.SelectedVectorParameter hp C).1) =
      κ.vectorParameter hp C j := rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase
