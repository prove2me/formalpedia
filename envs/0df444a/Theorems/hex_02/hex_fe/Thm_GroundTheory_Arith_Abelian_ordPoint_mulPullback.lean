-- Prove2me | Theorems.hex_02.hex_fe.Thm_GroundTheory_Arith_Abelian_ordPoint_mulPullback
-- name    : GroundTheory.Arith.Abelian.ordPoint_mulPullback
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:42:00.945135+00:00
-- url     : https://prove2.me/theorems/02feeab9-f071-57e5-8047-02cfc34fd2ae
-- title:
--   Abelian: ord Point mul Pullback
-- statement:
--   The Abelian construction uses the ord Point mul Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L87-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L87-L93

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

theorem GroundTheory.Arith.Abelian.ordPoint_mulPullback {n : ℤ} (hn : (n : F) ≠ 0) (hn0 : n ≠ 0) (P : W.toAffine.Point)
    {f : W.toAffine.FunctionField} (hf : f ≠ 0) :
    ordPoint W P (mulPullback W n hn0 f) = ordPoint W (n • P) f := by sorry
