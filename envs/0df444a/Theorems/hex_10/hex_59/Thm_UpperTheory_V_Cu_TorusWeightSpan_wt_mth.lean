-- Prove2me | Theorems.hex_10.hex_59.Thm_UpperTheory_V_Cu_TorusWeightSpan_wt_mth
-- name    : UpperTheory.V.Cu.TorusWeightSpan.wt_mth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:44:53.890492+00:00
-- url     : https://prove2.me/theorems/10599d5a-b5f2-54ea-95a1-cc507831eb19
-- title:
--   Torus Weight Span: wt mth
-- statement:
--   The Torus Weight Span construction uses the wt mth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PTorusY.lean#L77-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/PTorusY.lean#L77-L77

import Definitions.hex_5a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PromodularityCaseThree
import Definitions.hex_76.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_PTorusY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.TorusWeightSpan

theorem UpperTheory.V.Cu.TorusWeightSpan.wt_mth : ∀ i j : Fin 4, wt i j = -wTh → i = 3 ∧ j = 0 := by sorry
