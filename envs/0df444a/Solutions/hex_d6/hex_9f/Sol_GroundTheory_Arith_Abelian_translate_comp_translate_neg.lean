-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.translate_comp_translate_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:39:50.790405+00:00
-- url     : https://prove2.me/submissions/df978431-2940-4612-8424-9dbd9f745677

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Theorems.hex_7c.hex_a5.Thm_GroundTheory_Arith_Abelian_map_constPoint
import Theorems.hex_f0.hex_85.Thm_GroundTheory_Arith_Abelian_algHom_eq_of_map_genericPoint
import Theorems.hex_f2.hex_6f.Thm_GroundTheory_Arith_Abelian_map_id_genericPoint
import Theorems.hex_0c.hex_36.Thm_GroundTheory_Arith_Abelian_map_translate_genericPoint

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
theorem _root_.solution (R : W.toAffine.Point) :
    (translate W R).comp (translate W (-R)) = AlgHom.id F W.toAffine.FunctionField := by
  apply algHom_eq_of_map_genericPoint
  rw [← Point.map_map, map_translate_genericPoint, map_add, map_translate_genericPoint,
    map_constPoint, add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero, map_id_genericPoint]
end GroundTheory.Arith.Abelian
