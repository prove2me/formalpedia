-- Prove2me | Theorems.hex_0b.hex_19.Thm_GlobalTheory_CentralStepEigen_aeval_apply_comm
-- name    : GlobalTheory.CentralStepEigen.aeval_apply_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:57:58.660926+00:00
-- url     : https://prove2.me/theorems/0b196a1a-6e13-41bc-9fca-d8ff3af42b57
-- title:
--   Central Step Eigen: aeval apply comm
-- statement:
--   The Central Step Eigen construction uses the aeval apply comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationCentralCharacterIsolate.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationCentralCharacterIsolate.lean#L39-L47

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_59.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharacterIsolate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
noncomputable section
open GlobalTheory
open GlobalTheory.CentralStepEigen
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CentralStepEigen.aeval_apply_comm (T U : Module.End ℂ V) (h : U * T = T * U) (f : Polynomial ℂ) (v : V) :
    Polynomial.aeval T f (U v) = U (Polynomial.aeval T f v) := by sorry
