-- Prove2me | Theorems.hex_26.hex_39.Thm_GlobalTheory_Survey_MatrixExponentialEntries_compact_one
-- name    : GlobalTheory.Survey.MatrixExponentialEntries.compact_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:39:41.06814+00:00
-- url     : https://prove2.me/theorems/2639b903-bfd6-444d-aa62-d381f9985d08
-- title:
--   Matrix Exponential Entries: compact one
-- statement:
--   The Matrix Exponential Entries construction uses the compact one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/MatrixExponentialEntries.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/MatrixExponentialEntries.lean#L48-L56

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

theorem GlobalTheory.Survey.MatrixExponentialEntries.compact_one (ε : Fin 1 → Bool) : CompactSpace (UJ ε) := by sorry
