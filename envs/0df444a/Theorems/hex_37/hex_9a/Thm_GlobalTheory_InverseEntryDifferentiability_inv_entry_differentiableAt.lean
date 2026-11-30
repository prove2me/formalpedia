-- Prove2me | Theorems.hex_37.hex_9a.Thm_GlobalTheory_InverseEntryDifferentiability_inv_entry_differentiableAt
-- name    : GlobalTheory.InverseEntryDifferentiability.inv_entry_differentiableAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:42:57.799528+00:00
-- url     : https://prove2.me/theorems/379a105d-8af1-52fb-97e3-4e1dd55cb88e
-- title:
--   Inverse Entry Differentiability: inv entry differentiable At
-- statement:
--   The Inverse Entry Differentiability construction uses the inv entry differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvEntryDifferentiableAt.lean#L42-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvEntryDifferentiableAt.lean#L42-L52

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

theorem GlobalTheory.InverseEntryDifferentiability.inv_entry_differentiableAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {n : Type} [Fintype n] [DecidableEq n] (f : F → Matrix n n ℂ) (x : F)
    (hf : ∀ i j : n, DifferentiableAt ℂ (fun y : F => f y i j) x) (hu : IsUnit (f x))
    (i j : n) : DifferentiableAt ℂ (fun y : F => (f y)⁻¹ i j) x := by sorry
