-- Prove2me | solution 3 for GroundTheory.Arith.Modular.Weierstrass.val_scalarAway
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:41:24.224726+00:00
-- url     : https://prove2.me/submissions/63e5226c-e65a-485a-bc3a-9ec33a3709bb

import Mathlib
import Definitions.hex_02.hex_57.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassCharts
import Definitions.hex_7c.hex_52.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry DirectSum
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Modular
attribute [local instance] MvPolynomial.gradedAlgebra
open GroundTheory.Arith.Modular.Weierstrass
open MvPolynomial HomogeneousLocalization
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
theorem solution (j : Fin 3) (r : R) :
    (scalarAway W j r).val = algebraMap (HomRing W) (Localization.Away (var W j)) (algebraMap R _ r) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold scalarAway; try unfold val; try unfold algebraMap; first | rfl | simp_all | ring | omega | grind | aesop)
