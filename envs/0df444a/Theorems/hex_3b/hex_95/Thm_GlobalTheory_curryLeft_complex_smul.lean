-- Prove2me | Theorems.hex_3b.hex_95.Thm_GlobalTheory_curryLeft_complex_smul
-- name    : GlobalTheory.curryLeft_complex_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:19:39.084573+00:00
-- url     : https://prove2.me/theorems/3b95f106-b5f3-5e14-9284-27313ad5dd6b
-- title:
--   Global Theory: curry Left complex smul
-- statement:
--   The Global Theory construction uses the curry Left complex smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFDerivWeightedIntegral.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedFDerivWeightedIntegral.lean#L6-L11

import Mathlib
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWeightedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.curryLeft_complex_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) (c : ℂ)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => V) ℂ) :
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ (c • f)
      = c • continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ f := by sorry
