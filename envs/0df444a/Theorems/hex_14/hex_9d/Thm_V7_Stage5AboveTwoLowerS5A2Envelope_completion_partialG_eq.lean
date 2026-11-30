-- Prove2me | Theorems.hex_14.hex_9d.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completion_partialG_eq
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.completion_partialG_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:15:22.499807+00:00
-- url     : https://prove2.me/theorems/149d4d68-f27f-45e6-9d24-fb10fa4584b7
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: completion partial G eq
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the completion partial G eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L500-L538
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L500-L538

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.completion_partialG_eq
    (data₁ data₂ : LowerCompletionData p d T) (hT : 1 ≤ T)
    (hdelta : data₁.delta = data₂.delta)
    (hsteps₁ : ∀ t < T,
      (∀ s < t, data₁.sigma s ≠ data₁.sigma t) ∧
      (data₁.xi t = 1 ∨ data₁.xi t = -1) ∧
      ResistingMaximumAt data₁ t)
    (hsteps₂ : ∀ t < T,
      (∀ s < t, data₂.sigma s ≠ data₂.sigma t) ∧
      (data₂.xi t = 1 ∨ data₂.xi t = -1) ∧
      ResistingMaximumAt data₂ t) (x : Point d) :
    data₂.partialG (T - 1)
      (completionQ data₁ data₂ (fun t ht => (hsteps₁ t ht).1)
        (fun t ht => (hsteps₂ t ht).1) x) =
      data₁.partialG (T - 1) x := by sorry
