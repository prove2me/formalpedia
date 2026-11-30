-- Prove2me | Theorems.hex_29.hex_46.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_numeric_ninth_arith
-- name    : Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.numeric_ninth_arith
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:45:41.525158+00:00
-- url     : https://prove2.me/theorems/2946e506-cef1-5fb6-a54f-bc60700a316b
-- title:
--   Nu: numeric ninth arith
-- statement:
--   The Nu construction uses the numeric ninth arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/ThirdEstimateOfNumericFacts.lean#L130-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/ThirdEstimateOfNumericFacts.lean#L130-L185

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_13.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_ThirdEstimateOfNumericFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
open Formalism.MainNotions.AuxBlock8.Pf.G5.Nu

theorem Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.numeric_ninth_arith (Xpp θ lg w a x S Y X' z : ℝ) (hXw : Xpp * w = a) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hlg0 : 0 ≤ lg) (hlg : lg ≤ 2 * x) (hlgY : lg ≤ Y) (hw1 : 1 ≤ w) (hx : 0 < x)
    (hq1 : 8 * x * θ ^ 2 ≤ z) (hq2 : 16 * x * θ ≤ z * Xpp) (hS0 : 0 ≤ S) (hSY : S ≤ Y) (hY : 10 ≤ Y) (hX1 : 1 ≤ Xpp)
    (hXY : Xpp ≤ X' * Y) (hX'0 : 0 ≤ X') (e7 : Y ^ 7 * X' ≤ a * z) :
    (Xpp * (θ + 3 * S / w) + 2) * (lg * (θ * w + S)) ≤ a * z := by sorry
