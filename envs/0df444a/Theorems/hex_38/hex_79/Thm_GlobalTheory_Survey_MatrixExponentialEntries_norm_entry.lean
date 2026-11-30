-- Prove2me | Theorems.hex_38.hex_79.Thm_GlobalTheory_Survey_MatrixExponentialEntries_norm_entry
-- name    : GlobalTheory.Survey.MatrixExponentialEntries.norm_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:36:22.189204+00:00
-- url     : https://prove2.me/theorems/38791d5c-c086-4d5b-bf37-474276d85345
-- title:
--   Matrix Exponential Entries: norm entry
-- statement:
--   The Matrix Exponential Entries construction uses the norm entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/MatrixExponentialEntries.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/MatrixExponentialEntries.lean#L12-L18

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

theorem GlobalTheory.Survey.MatrixExponentialEntries.norm_entry {ε : Fin 1 → Bool} {g : M₁} (hg : inUJ ε g) : ‖g 0 0‖ = 1 := by sorry
