-- Prove2me | Theorems.hex_43.hex_5f.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionPerm_spec
-- name    : V7.Stage5AboveTwoLowerS5A2Envelope.completionPerm_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:15:00.622797+00:00
-- url     : https://prove2.me/theorems/435fa433-516e-4b27-85e9-509d65288f18
-- title:
--   Stage5 Above Two Lower S5 A2 Envelope: completion Perm spec
-- statement:
--   The Stage5 Above Two Lower S5 A2 Envelope construction uses the completion Perm spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L341-L352
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/OptimizerRadius.lean#L341-L352

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair

theorem V7.Stage5AboveTwoLowerS5A2Envelope.completionPerm_spec
    (data₁ data₂ : LowerCompletionData p d T)
    (hdistinct₁ : ∀ t < T, ∀ s < t, data₁.sigma s ≠ data₁.sigma t)
    (hdistinct₂ : ∀ t < T, ∀ s < t, data₂.sigma s ≠ data₂.sigma t)
    (i : Fin T) :
    completionPerm data₁ data₂ hdistinct₁ hdistinct₂ (data₁.sigma i.val) =
      data₂.sigma i.val := by sorry
