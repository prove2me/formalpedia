-- Prove2me | Theorems.hex_2e.hex_05.Thm_GroundTheory_Arith_Abelian_valuationPoint_mulPullback
-- name    : GroundTheory.Arith.Abelian.valuationPoint_mulPullback
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:40:46.884601+00:00
-- url     : https://prove2.me/theorems/2e05217b-6e3b-50df-a423-aa161258dddf
-- title:
--   Abelian: valuation Point mul Pullback
-- statement:
--   The Abelian construction uses the valuation Point mul Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsPullback.lean#L80-L85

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

theorem GroundTheory.Arith.Abelian.valuationPoint_mulPullback {n : ℤ} (hn : (n : F) ≠ 0) (hn0 : n ≠ 0)
    (P : W.toAffine.Point) (f : W.toAffine.FunctionField) :
    valuationPoint W P (mulPullback W n hn0 f) = valuationPoint W (n • P) f := by sorry
