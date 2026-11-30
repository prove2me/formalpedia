-- Prove2me | Theorems.hex_2d.hex_0e.Thm_GroundTheory_Arith_Abelian_translate_mulPullback_of_zsmul_eq_zero
-- name    : GroundTheory.Arith.Abelian.translate_mulPullback_of_zsmul_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:17:37.985059+00:00
-- url     : https://prove2.me/theorems/2d0e6b1c-ef2c-5620-a593-4080ef298034
-- title:
--   Abelian: translate mul Pullback of zsmul eq zero
-- statement:
--   The Abelian construction uses the translate mul Pullback of zsmul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilTranslate.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilTranslate.lean#L75-L80

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField

theorem GroundTheory.Arith.Abelian.translate_mulPullback_of_zsmul_eq_zero {n : ℤ} (hn : n ≠ 0) {S : W.toAffine.Point}
    (hS : n • S = 0) (f : W.toAffine.FunctionField) :
    translate W S (mulPullback W n hn f) = mulPullback W n hn f := by sorry
