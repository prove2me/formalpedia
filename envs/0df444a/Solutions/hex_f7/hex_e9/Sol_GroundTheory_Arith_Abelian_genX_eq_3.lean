-- Prove2me | solution 3 for GroundTheory.Arith.Abelian.genX_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:49.209485+00:00
-- url     : https://prove2.me/submissions/e3f5be87-022e-417b-8977-2aaaaf9a840b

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
theorem solution : genX W = algebraMap F[X] W.toAffine.FunctionField X := by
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
  | (try unfold genX; try unfold algebraMap; try unfold W.toAffine.FunctionField; first | rfl | ring | abel | norm_num | simp_all | grind)
