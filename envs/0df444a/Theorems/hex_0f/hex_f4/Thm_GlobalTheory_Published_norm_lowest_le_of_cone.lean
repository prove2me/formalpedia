-- Prove2me | Theorems.hex_0f.hex_f4.Thm_GlobalTheory_Published_norm_lowest_le_of_cone
-- name    : GlobalTheory.Published.norm_lowest_le_of_cone
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:51.813829+00:00
-- url     : https://prove2.me/theorems/0ff42c18-b880-5188-bae7-9a7c4703e288
-- title:
--   Published: norm lowest le of cone
-- statement:
--   The Published construction uses the norm lowest le of cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DiscreteSeriesUpqExistsIffDsExists.lean#L56-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/DiscreteSeriesUpqExistsIffDsExists.lean#L56-L87

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.norm_lowest_le_of_cone {N : ℕ} (ε : Fin N → Bool) (lam μ : Fin N → ℝ) (hl : Antitone lam)
    (c : Fin N → Fin N → ℕ) (hc : ∀ a b, c a b ≠ 0 → a < b)
    (hμ : μ = lam + rhoN ε - rhoC ε + ∑ a, ∑ b, (c a b : ℝ) • root a b) :
    nsq (lam + rhoN ε - rhoC ε + (2 : ℝ) • rhoC ε) ≤ nsq (μ + (2 : ℝ) • rhoC ε) := by sorry
