-- Prove2me | Theorems.hex_1c.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_AI_length_ker_swap
-- name    : ReciprocityTheory.ChartRestriction.G.AI.length_ker_swap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T09:55:10.70899+00:00
-- url     : https://prove2.me/theorems/1c4c7c5d-81b0-40da-b4aa-e7808d9a5eb6
-- title:
--   AI: length ker swap
-- statement:
--   The AI construction uses the length ker swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/LengthEqOfSurjOfKerEq.lean#L20-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/LengthEqOfSurjOfKerEq.lean#L20-L67

import Definitions.hex_c0.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_LocalLengthAdditivityTorsionFree
import Definitions.hex_13.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_LengthEqOfSurjOfKerEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI
universe u

theorem ReciprocityTheory.ChartRestriction.G.AI.length_ker_swap {A : Type u} [CommRing A] [IsDomain A] (a b : A) (ha : a ≠ 0) (hb : b ≠ 0) :
    Module.length A (LinearMap.ker (LinearMap.lsmul A (A ⧸ Ideal.span {a}) b)) =
      Module.length A (LinearMap.ker (LinearMap.lsmul A (A ⧸ Ideal.span {b}) a)) := by sorry
