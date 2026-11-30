-- Prove2me | Theorems.hex_32.hex_28.Thm_GlobalTheory_CentralStepEigen_aeval_sub_mem
-- name    : GlobalTheory.CentralStepEigen.aeval_sub_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:57:40.028555+00:00
-- url     : https://prove2.me/theorems/322854ec-a263-569b-bccf-8699469390a3
-- title:
--   Central Step Eigen: aeval sub mem
-- statement:
--   The Central Step Eigen construction uses the aeval sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationCentralCharacterIsolate.lean#L13-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationCentralCharacterIsolate.lean#L13-L37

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

theorem GlobalTheory.CentralStepEigen.aeval_sub_mem (T : Module.End ℂ V) (A : Submodule ℂ V) (hA : ∀ x ∈ A, T x ∈ A) (a : ℂ)
    (w : V) (hw : T w - a • w ∈ A) (f : Polynomial ℂ) :
    Polynomial.aeval T f w - f.eval a • w ∈ A := by sorry
