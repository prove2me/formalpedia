-- Prove2me | Theorems.hex_32.hex_42.Thm_Formalism_DworkPowerSeriesWeights_OddLevelGainBounds_tsum_le_of_dominated
-- name    : Formalism.DworkPowerSeriesWeights.OddLevelGainBounds.tsum_le_of_dominated
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:54:19.727594+00:00
-- url     : https://prove2.me/theorems/32429944-bd43-45c5-9366-2324c4a907c7
-- title:
--   Odd Level Gain Bounds: tsum le of dominated
-- statement:
--   The Odd Level Gain Bounds construction uses the tsum le of dominated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/OneLetterGaussJets/OneLetterGaussProofs/CompanionTheory.lean#L148-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/OneLetterGaussJets/OneLetterGaussProofs/CompanionTheory.lean#L148-L154

import Definitions.hex_55.hex_0a.Def_Formalism_GaussJetBounds_OneLetterGaussJets_StatementN
import Definitions.hex_73.hex_8a.Def_Formalism_IncomingBounds_WeightIdentities
import Definitions.hex_f5.hex_0e.Def_Formalism_GaussJetBounds_OneLetterGaussJets_OneLetterGaussProofs_CompanionTheory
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
universe u v w
open Formalism Formalism.DworkPowerSeriesWeights Formalism.DworkPowerSeriesWeights.OddLevelGainBounds
open Formalism.IncomingBounds

theorem Formalism.DworkPowerSeriesWeights.OddLevelGainBounds.tsum_le_of_dominated {f g b : ℕ → ℝ} (hg0 : ∀ e, 0 ≤ g e) (hgf : ∀ e, g e ≤ f e)
    (hfb : ∀ e, f e ≤ b e) (hb : Summable b) : ∑' e, g e ≤ ∑' e, f e := by sorry
