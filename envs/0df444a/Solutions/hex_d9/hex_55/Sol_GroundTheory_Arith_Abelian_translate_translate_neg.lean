-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.translate_translate_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:53:31.786994+00:00
-- url     : https://prove2.me/submissions/2044663c-ead5-4d4f-984a-6f8a0e275aad

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Theorems.hex_d6.hex_9f.Thm_GroundTheory_Arith_Abelian_translate_comp_translate_neg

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
variable [IsAlgClosed F]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (R : W.toAffine.Point) (f : W.toAffine.FunctionField) :
    translate W R (translate W (-R) f) = f :=
  DFunLike.congr_fun (translate_comp_translate_neg W R) f
end GroundTheory.Arith.Abelian
