-- Prove2me | Theorems.hex_07.hex_de.Thm_Formalism_MainNotions_AuxBlock8_Pf_tot_arith
-- name    : Formalism.MainNotions.AuxBlock8.Pf.tot_arith
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:56:35.096205+00:00
-- url     : https://prove2.me/theorems/07de8807-022e-5d3e-9b6a-00a76623eb62
-- title:
--   Pf: tot arith
-- statement:
--   The Pf construction uses the tot arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/MeanNum.lean#L124-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/MeanNum.lean#L124-L150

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

theorem Formalism.MainNotions.AuxBlock8.Pf.tot_arith (x ε m T : ℝ) (hx : 1 < x) (hε : 0 < ε) (hm0 : 0 ≤ m) (hT0 : 0 ≤ T)
    (e2 : m ≤ x ^ (ε / 100) * x ^ (1 / 2 : ℝ)) (e3 : T ≤ 2 * x ^ (2 + 8 * ε + ε / 100))
    (f7 : 48 * x ^ (ε + ε / 100 + 1 / 2 + (2 + 8 * ε + ε / 100) + -12 + ε / 3 + ε / 3) ≤ x ^ (-9 : ℝ)) :
    (x ^ ε + 1) * m * T * x ^ (-12 : ℝ) * (x ^ (ε / 3) * (2 + x ^ (ε / 3))) ≤ x ^ (-9 : ℝ) / 4 := by sorry
