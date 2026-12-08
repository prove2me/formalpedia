-- Prove2me | solution 3 for GroundTheory.Arith.Abelian.map_id_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:37:33.713753+00:00
-- url     : https://prove2.me/submissions/615bb168-dd33-4f6f-9b8d-79114c1daac4

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
variable [W.IsElliptic]
omit [DecidableEq F]
theorem solution :
    Point.map (AlgHom.id F W.toAffine.FunctionField) (genericPoint W) = genericPoint W := by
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
  | (try unfold Point.map; try unfold AlgHom.id; try unfold W.toAffine.FunctionField; first | rfl | ring | abel | norm_num | simp_all | grind)
