-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.fullShape_outcome_exhaustive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:20:11.723257+00:00
-- url     : https://prove2.me/submissions/6281dccb-4a28-48cc-9ccb-cd7461971445

import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
import Definitions.hex_04.hex_99.Def_V7_Proofs_Stage2_GuardSoundness
import Definitions.hex_a4.hex_25.Def_V7_Proofs_Stage3BelowTwoS3F_Certificate

set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution
    (hshape : FullShape p eps M D x0 oracle report m₁ m₂) :
    TrialOutcomeExhaustive report := by
  cases hshape with
  | primalSuccess m hm0 hmn hsmall hprior => exact Or.inl ⟨_, rfl⟩
  | primalScale m hm0 hmn hprior hlarge hfail => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | dualSuccess m hm0 hmn hP hQ hsmall => exact Or.inl ⟨_, rfl⟩
  | dualScale m hm0 hmn hP hQ hlarge hfail => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | radius hP hQ hlarge => exact Or.inr (Or.inr ⟨_, rfl⟩)
end V7.Stage3BelowTwoS3F
