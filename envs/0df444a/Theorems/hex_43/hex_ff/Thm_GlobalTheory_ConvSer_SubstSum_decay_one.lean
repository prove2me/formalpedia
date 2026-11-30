-- Prove2me | Theorems.hex_43.hex_ff.Thm_GlobalTheory_ConvSer_SubstSum_decay_one
-- name    : GlobalTheory.ConvSer.SubstSum.decay_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:54:33.368254+00:00
-- url     : https://prove2.me/theorems/43ff743b-ee3b-4d63-b16b-741ea21d9195
-- title:
--   Subst Sum: decay one
-- statement:
--   The Subst Sum construction uses the decay one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstHasSumAndBounds.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstHasSumAndBounds.lean#L14-L18

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_4a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstHasSumAndBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.SubstSum
variable {K : Type} [NormedField K] [IsUltrametricDist K] {τ : Type}
omit [IsUltrametricDist K]

theorem GlobalTheory.ConvSer.SubstSum.decay_one (θ : ℝ) : Decay θ 0 (1 : MvPowerSeries τ K) := by sorry
