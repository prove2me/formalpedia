-- Prove2me | Theorems.hex_34.hex_4b.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_xpow_le_exp
-- name    : Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.xpow_le_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:44:36.66966+00:00
-- url     : https://prove2.me/theorems/344b2279-3bd8-4ade-a972-0ff7636eff79
-- title:
--   Nu: xpow le exp
-- statement:
--   The Nu construction uses the xpow le exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NumData.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NumData.lean#L45-L47

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5 Formalism.MainNotions.AuxBlock8.Pf.G5.Nu

theorem Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.xpow_le_exp (x N y : ℝ) (hx : 0 < x) (h : N * Real.log x ≤ y) : x ^ N ≤ Real.exp y := by sorry
