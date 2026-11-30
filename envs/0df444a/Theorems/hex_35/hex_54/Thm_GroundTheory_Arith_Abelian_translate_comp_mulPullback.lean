-- Prove2me | Theorems.hex_35.hex_54.Thm_GroundTheory_Arith_Abelian_translate_comp_mulPullback
-- name    : GroundTheory.Arith.Abelian.translate_comp_mulPullback
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:14:46.981961+00:00
-- url     : https://prove2.me/theorems/355467dd-3818-40ed-892b-529fa63e561b
-- title:
--   Abelian: translate comp mul Pullback
-- statement:
--   The Abelian construction uses the translate comp mul Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L31-L36

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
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
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
variable [IsAlgClosed F]

theorem GroundTheory.Arith.Abelian.translate_comp_mulPullback {n : ℤ} (hn : n ≠ 0) (P : W.toAffine.Point) :
    (translate W P).comp (mulPullback W n hn) = (mulPullback W n hn).comp (translate W (n • P)) := by sorry
