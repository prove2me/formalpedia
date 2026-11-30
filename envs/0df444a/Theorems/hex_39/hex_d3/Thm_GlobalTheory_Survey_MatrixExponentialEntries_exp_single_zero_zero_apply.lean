-- Prove2me | Theorems.hex_39.hex_d3.Thm_GlobalTheory_Survey_MatrixExponentialEntries_exp_single_zero_zero_apply
-- name    : GlobalTheory.Survey.MatrixExponentialEntries.exp_single_zero_zero_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:27:00.106522+00:00
-- url     : https://prove2.me/theorems/39d3b516-4ad2-51ef-88f5-ea4823346a4a
-- title:
--   Matrix Exponential Entries: exp single zero zero apply
-- statement:
--   The Matrix Exponential Entries construction uses the exp single zero zero apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/MatrixExponentialEntries.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/MatrixExponentialEntries.lean#L111-L115

import Mathlib
import Definitions.hex_9b.hex_12.Def_Formalism_PeriodIntegrals_CapelliEig
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_MatrixExponentialEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.MatrixExponentialEntries
open PI.UpqRep

theorem GlobalTheory.Survey.MatrixExponentialEntries.exp_single_zero_zero_apply (z : ℂ) : (NormedSpace.exp (z • (Matrix.single 0 0 1 : M₁))) 0 0 = Complex.exp z := by sorry
