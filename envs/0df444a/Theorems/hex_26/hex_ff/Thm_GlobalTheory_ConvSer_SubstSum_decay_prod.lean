-- Prove2me | Theorems.hex_26.hex_ff.Thm_GlobalTheory_ConvSer_SubstSum_decay_prod
-- name    : GlobalTheory.ConvSer.SubstSum.decay_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:54:45.028809+00:00
-- url     : https://prove2.me/theorems/26fff751-5208-51a1-b9d8-8bdd49ac56ce
-- title:
--   Subst Sum: decay prod
-- statement:
--   The Subst Sum construction uses the decay prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstHasSumAndBounds.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MvPowerSeriesConvergentSubstHasSumAndBounds.lean#L43-L52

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

theorem GlobalTheory.ConvSer.SubstSum.decay_prod {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {σ : Type} (t : Finset σ)
    (s : σ → MvPowerSeries τ K) (hs : ∀ i, Decay θ 1 (s i)) (ν : σ → ℕ) :
    Decay θ (∑ i ∈ t, ν i) (∏ i ∈ t, s i ^ ν i) := by sorry
