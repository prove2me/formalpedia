-- Prove2me | Theorems.hex_33.hex_f4.Thm_GlobalTheory_Published_TemperedSub_exists_haar
-- name    : GlobalTheory.Published.TemperedSub.exists_haar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:58:39.882588+00:00
-- url     : https://prove2.me/theorems/33f42ea4-d531-52d9-afba-d08d1251a6d5
-- title:
--   Tempered Sub: exists haar
-- statement:
--   The Tempered Sub construction uses the exists haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ConclusionOfStepsOne.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ConclusionOfStepsOne.lean#L12-L17

import Mathlib
import Definitions.hex_25.hex_6e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_TemperedSubrepresentation
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ConclusionOfStepsOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.GKModule GlobalTheory.RealInd
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.TemperedSub
variable {n a : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.Published.TemperedSub.exists_haar (D : Datum ε) :
    ∃ μ : Measure ↥(KG ε ⊓ D.M), μ.IsHaarMeasure ∧ IsProbabilityMeasure μ := by sorry
