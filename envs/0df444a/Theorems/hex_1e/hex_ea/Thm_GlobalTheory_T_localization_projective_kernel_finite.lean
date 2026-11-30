-- Prove2me | Theorems.hex_1e.hex_ea.Thm_GlobalTheory_T_localization_projective_kernel_finite
-- name    : GlobalTheory.T.localization_projective_kernel_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:31:30.172743+00:00
-- url     : https://prove2.me/theorems/1eea4e37-c739-4086-9c9c-f57796ec7643
-- title:
--   T: localization projective kernel finite
-- statement:
--   The T construction uses the localization projective kernel finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationProjectiveKernelFiniteStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationProjectiveKernelFiniteStatement.lean#L6-L10

import Mathlib
import Definitions.hex_0c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationProjectiveKernelFinite
import Mathlib
import Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationProjectiveKernelFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localization_projective_kernel_finite : ∀ (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M],
  Module.Projective (Localization.Away f) (LocalizedModule (Submonoid.powers f) M) →
  ∀ (n : ℕ) (π : (Fin n → A) →ₗ[A] M), Function.Surjective π →
  Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) (LinearMap.ker π)) := by sorry
