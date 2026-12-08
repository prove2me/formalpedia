-- Prove2me | solution 3 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.MixedFaceCase.vectorParameter_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:45.512267+00:00
-- url     : https://prove2.me/submissions/b1573d60-2639-49f7-ae2c-bae0441cabd4

import Definitions.hex_57.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBCoordinateSplit
import Definitions.hex_72.hex_67.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSelectedVectorBlock
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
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
theorem solution
    (κ : MixedFaceCase hp C) :
    κ.vectorParameter hp C κ.coordinate = κ.selectedParameter hp C := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold vectorParameter; try unfold coordinate; try unfold selectedParameter; first | rfl | ring | abel | norm_num | simp_all | grind)
