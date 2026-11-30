-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.algebraMap_XClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:11:36.016585+00:00
-- url     : https://prove2.me/submissions/747861a3-b8af-4419-a8e6-4d3f43a14068

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Theorems.hex_22.hex_95.Thm_GroundTheory_Arith_Abelian_algebraMap_C_functionField
import Theorems.hex_97.hex_b9.Thm_GroundTheory_Arith_Abelian_algebraMap_X_sub_C
import Theorems.hex_f7.hex_e9.Thm_GroundTheory_Arith_Abelian_genX_eq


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
local notation "ι" => algebraMap F (WeierstrassCurve.Affine.FunctionField
  (WeierstrassCurve.toAffine W))
omit [DecidableEq F] [IsAlgClosed F] [W.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (x : F) :
    algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField (XClass W.toAffine x) =
      genX W - ι x := by
  rw [← algebraMap_X_sub_C, ← IsScalarTower.algebraMap_apply, map_sub,
    algebraMap_C_functionField, ← genX_eq]
end GroundTheory.Arith.Abelian
