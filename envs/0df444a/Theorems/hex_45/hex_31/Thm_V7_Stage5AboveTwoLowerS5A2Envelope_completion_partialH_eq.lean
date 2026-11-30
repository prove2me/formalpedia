-- Prove2me | Theorems.hex_45.hex_31.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completion_partialH_eq
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.completion_partialH_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:16:01.136796+00:00
-- url     : https://prove2.me/theorems/45312f99-490b-4b0c-96f4-1f907573867f
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: completion partial H eq
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the completion partial H eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L540-L571
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L540-L571

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.completion_partialH_eq
    (data₁ data₂ : LowerCompletionData p d T) (hT : 1 ≤ T)
    (hdelta : data₁.delta = data₂.delta)
    (hsteps₁ : ∀ t < T,
      (∀ s < t, data₁.sigma s ≠ data₁.sigma t) ∧
      (data₁.xi t = 1 ∨ data₁.xi t = -1) ∧
      ResistingMaximumAt data₁ t ∧
      (∀ x, data₁.partialH t x =
        max (data₁.partialG t x / 2) (lpNorm p x - 3 / 2)))
    (hsteps₂ : ∀ t < T,
      (∀ s < t, data₂.sigma s ≠ data₂.sigma t) ∧
      (data₂.xi t = 1 ∨ data₂.xi t = -1) ∧
      ResistingMaximumAt data₂ t ∧
      (∀ x, data₂.partialH t x =
        max (data₂.partialG t x / 2) (lpNorm p x - 3 / 2)))
    (x : Point d) :
    data₂.partialH (T - 1)
      (completionQ data₁ data₂ (fun t ht => (hsteps₁ t ht).1)
        (fun t ht => (hsteps₂ t ht).1) x) =
      data₁.partialH (T - 1) x := by sorry
