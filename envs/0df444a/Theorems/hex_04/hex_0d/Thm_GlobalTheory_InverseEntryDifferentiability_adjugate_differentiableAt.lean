-- Prove2me | Theorems.hex_04.hex_0d.Thm_GlobalTheory_InverseEntryDifferentiability_adjugate_differentiableAt
-- name    : GlobalTheory.InverseEntryDifferentiability.adjugate_differentiableAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:42:58.607909+00:00
-- url     : https://prove2.me/theorems/040d5a00-2481-4a9d-92d1-873847baa50c
-- title:
--   Inverse Entry Differentiability: adjugate differentiable At
-- statement:
--   The Inverse Entry Differentiability construction uses the adjugate differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvEntryDifferentiableAt.lean#L28-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvEntryDifferentiableAt.lean#L28-L40

import Mathlib
import Definitions.hex_35.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvEntryDifferentiableAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InverseEntryDifferentiability
open Matrix

theorem GlobalTheory.InverseEntryDifferentiability.adjugate_differentiableAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {n : Type} [Fintype n] [DecidableEq n] (g : F → Matrix n n ℂ) (x : F)
    (hg : ∀ i j : n, DifferentiableAt ℂ (fun y : F => g y i j) x) (i j : n) :
    DifferentiableAt ℂ (fun y : F => (g y).adjugate i j) x := by sorry
