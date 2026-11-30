-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.app_add_constMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:43:47.200401+00:00
-- url     : https://prove2.me/submissions/f5287a46-1dbc-4599-883e-5e286b05ea66

import Mathlib
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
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
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') {L : Type*} [Field L] [Algebra F L] [DecidableEq L]
    {P : (E.baseChange L).toAffine.Point} (hP : IsGenPt E P) (R : E.toAffine.Point)
    (h : IsGenPt E (P + constMap E L R)) :
    φ.app (P + constMap E L R) h = φ.app P hP + constMap E' L (φ.pointMap R) := by
  have e : genEval E (P + constMap E L R) h = (genEval E P hP).comp (translate E R) := by
    refine (eq_genEval E _ ?_ h).symm
    rw [← Point.map_map, map_translate_genericPoint, map_add, map_genEval_genericPoint]
    exact congrArg _ (map_constMap E _ R)
  rw [app, e, ← Point.map_map, map_translate, map_add, map_constMap]
  rfl
end GroundTheory.Arith.Abelian.Isogeny
