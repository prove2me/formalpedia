-- Prove2me | solution 3 for GroundTheory.Arith.Abelian.evalAt_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:25:20.983018+00:00
-- url     : https://prove2.me/submissions/7dc2acfb-9391-411c-8bbd-891feaee74e3

import Mathlib
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_4d.hex_31.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FunctionFieldPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
variable {F : Type*} [Field F] (W : WeierstrassCurve F)
variable {L : Type*} [Field L] [Algebra F L] {u v : L}
theorem solution (h : (W.baseChange L).toAffine.Equation u v) (p : F[X][Y]) :
    evalAt W h (CoordinateRing.mk W p) = p.eval₂ (eval₂RingHom (algebraMap F L) u) v := by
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
  | (try unfold evalAt; try unfold CoordinateRing.mk; try unfold algebraMap; first | rfl | ring | abel | norm_num | simp_all | grind)
