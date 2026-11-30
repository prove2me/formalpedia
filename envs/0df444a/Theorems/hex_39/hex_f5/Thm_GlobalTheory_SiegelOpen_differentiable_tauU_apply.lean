-- Prove2me | Theorems.hex_39.hex_f5.Thm_GlobalTheory_SiegelOpen_differentiable_tauU_apply
-- name    : GlobalTheory.SiegelOpen.differentiable_tauU_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:36.832575+00:00
-- url     : https://prove2.me/theorems/39f56125-8b69-4e50-9b38-f85d251b3731
-- title:
--   Siegel Open: differentiable tau U apply
-- statement:
--   The Siegel Open construction uses the differentiable tau U apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPeriodMapSimplyConnected.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPeriodMapSimplyConnected.lean#L26-L30

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SiegelOpen
open GlobalTheory

theorem GlobalTheory.SiegelOpen.differentiable_tauU_apply (g : ℕ) (i j : Fin g) :
    Differentiable ℂ (fun s : symMat g => tauU s i j) := by sorry
