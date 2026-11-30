-- Prove2me | Theorems.hex_39.hex_2d.Thm_Formalism_MainNotions_AuxBlock8_Pf_second_level_lt_good_of_log
-- name    : Formalism.MainNotions.AuxBlock8.Pf.second_level_lt_good_of_log
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:08:22.012668+00:00
-- url     : https://prove2.me/theorems/392d9344-d02e-5bd9-98de-f56df23272d5
-- title:
--   Pf: second level lt good of log
-- statement:
--   The Pf construction uses the second level lt good of log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/MeanNum.lean#L168-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/MeanNum.lean#L168-L214

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf

theorem Formalism.MainNotions.AuxBlock8.Pf.second_level_lt_good_of_log {D : D7} (L : SizeData₂ D) (hS : Formalism.MainNotions.SizesAt L) (hx : Real.exp 1 ≤ L.sc.x)
    (h : 514 * Real.log L.sc.x ≤ L.sc.x ^ (L.sc.eps / 8)) : L2 D L.sc < goodU L.sc.delta1 := by sorry
