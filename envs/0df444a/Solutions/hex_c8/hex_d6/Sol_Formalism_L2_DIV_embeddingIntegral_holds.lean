-- Prove2me | solution 1 for Formalism.L2.DIV.embeddingIntegral_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:07:35.787271+00:00
-- url     : https://prove2.me/submissions/a182a3fe-8866-4581-a4de-1b7747d47bcb

import Definitions.hex_c0.hex_be.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_Statement
import Definitions.hex_8f.hex_d2.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormInvNatCastLeOfDvd
import Theorems.hex_1e.hex_03.Thm_Formalism_DworkPowerSeriesWeights_norm_l_lt_one
import Theorems.hex_ba.hex_30.Thm_Formalism_DworkPowerSeriesWeights_norm_l_pos
import Theorems.hex_60.hex_f7.Thm_Formalism_EigenvalueLevelCeiling_ramBasic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped BigOperators
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.DworkPowerSeriesWeights Formalism.DworkPowerSeriesWeights.OddLevelGainBounds Formalism.IncomingBounds
namespace Formalism.L2.DIV
theorem _root_.solution : EmbInt := by
  intro K _ _ _ w l _ ι hι a ha
  by_cases h : a = 0
  · rw [h, map_zero, norm_zero]
    exact zero_le_one
  · have hv : 0 ≤ vw w a := ha.resolve_left h
    have hr : (1 : ℤ) ≤ ramw w := (Formalism.EigenvalueLevelCeiling.ramBasic K w).2.1
    have hr' : (0 : ℝ) ≤ (ramw w : ℝ) := by
      have : (0 : ℤ) ≤ ramw w := by omega
      exact_mod_cast this
    have hv' : (0 : ℝ) ≤ (vw w a : ℝ) := by exact_mod_cast hv
    rw [hι a h]
    exact Real.rpow_le_one (norm_l_pos l).le (norm_l_lt_one l).le (div_nonneg hv' hr')
end Formalism.L2.DIV
