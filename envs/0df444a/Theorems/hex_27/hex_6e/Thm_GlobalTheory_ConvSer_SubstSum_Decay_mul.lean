-- Prove2me | Theorems.hex_27.hex_6e.Thm_GlobalTheory_ConvSer_SubstSum_Decay_mul
-- name    : GlobalTheory.ConvSer.SubstSum.Decay.mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:54:37.015496+00:00
-- url     : https://prove2.me/theorems/276ee0c4-ebd6-5ae7-ba93-ceaf3ae46cee
-- title:
--   Decay: mul
-- statement:
--   The Decay construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstHasSumAndBounds.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstHasSumAndBounds.lean#L20-L35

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

theorem GlobalTheory.ConvSer.SubstSum.Decay.mul {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {m n : ℕ} {S T : MvPowerSeries τ K}
    (hS : Decay θ m S) (hT : Decay θ n T) : Decay θ (m + n) (S * T) := by sorry
