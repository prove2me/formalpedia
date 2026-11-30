-- Prove2me | Theorems.hex_1c.hex_e7.Thm_GroundTheory_Arith_Abelian_mulPullback_ne_zero
-- name    : GroundTheory.Arith.Abelian.mulPullback_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:49:40.956063+00:00
-- url     : https://prove2.me/theorems/1ce71ef8-5e36-566a-944a-5f23810c27d3
-- title:
--   Abelian: mul Pullback ne zero
-- statement:
--   The Abelian construction uses the mul Pullback ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilTranslate.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilTranslate.lean#L71-L73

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
omit [DecidableEq F] [IsAlgClosed F]

theorem GroundTheory.Arith.Abelian.mulPullback_ne_zero {n : ℤ} (hn : n ≠ 0) {f : W.toAffine.FunctionField} (hf : f ≠ 0) :
    mulPullback W n hn f ≠ 0 := by sorry
