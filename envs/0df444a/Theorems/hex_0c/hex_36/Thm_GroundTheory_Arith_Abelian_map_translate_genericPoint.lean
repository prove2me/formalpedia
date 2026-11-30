-- Prove2me | Theorems.hex_0c.hex_36.Thm_GroundTheory_Arith_Abelian_map_translate_genericPoint
-- name    : GroundTheory.Arith.Abelian.map_translate_genericPoint
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:21:14.77913+00:00
-- url     : https://prove2.me/theorems/0c361d50-7b55-41ae-9c17-878fc3249318
-- title:
--   Abelian: map translate generic Point
-- statement:
--   The Abelian construction uses the map translate generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsTranslate.lean#L143-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsTranslate.lean#L143-L146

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
variable [IsAlgClosed F]

theorem GroundTheory.Arith.Abelian.map_translate_genericPoint (R : W.toAffine.Point) :
    Point.map (translate W R) (genericPoint W) = genericPoint W + constPoint W R := by sorry
