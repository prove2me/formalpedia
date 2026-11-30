-- Prove2me | Theorems.hex_3a.hex_50.Thm_GlobalTheory_finite_localized_ker_of_projective_away
-- name    : GlobalTheory.finite_localized_ker_of_projective_away
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:37.175892+00:00
-- url     : https://prove2.me/theorems/3a50b62d-6ea4-47e3-a4b1-c270eebb64b6
-- title:
--   Global Theory: finite localized ker of projective away
-- statement:
--   The Global Theory construction uses the finite localized ker of projective away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationProjectiveKernelFinite.lean#L6-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalizationProjectiveKernelFinite.lean#L6-L24

import Mathlib
import Definitions.hex_0c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationProjectiveKernelFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory

theorem GlobalTheory.finite_localized_ker_of_projective_away (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M]
  (hP : Module.Projective (Localization.Away f) (LocalizedModule (Submonoid.powers f) M))
  (n : ℕ) (π : (Fin n → A) →ₗ[A] M) (hπ : Function.Surjective π) :
  Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) (LinearMap.ker π)) := by sorry
