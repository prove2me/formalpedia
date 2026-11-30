-- Prove2me | Theorems.hex_40.hex_69.Thm_GroundTheory_Arith_Abelian_divisorOf_mulPullback
-- name    : GroundTheory.Arith.Abelian.divisorOf_mulPullback
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:46.339933+00:00
-- url     : https://prove2.me/theorems/40691e38-ce64-58d0-befd-795b9b3dbe7d
-- title:
--   Abelian: divisor Of mul Pullback
-- statement:
--   The Abelian construction uses the divisor Of mul Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L123-L127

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

theorem GroundTheory.Arith.Abelian.divisorOf_mulPullback {n : ℤ} (hn : (n : F) ≠ 0) (hn0 : n ≠ 0)
    {f : W.toAffine.FunctionField} (hf : f ≠ 0) :
    divisorOf W (mulPullback W n hn0 f) = mulPullbackDivisor W hn (divisorOf W f) := by sorry
