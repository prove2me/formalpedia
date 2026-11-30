-- Prove2me | Theorems.hex_3f.hex_3f.Thm_Formalism_MainNotions_N_Ln03_Pf_exists_basis_of_surjective
-- name    : Formalism.MainNotions.N.Ln03.Pf.exists_basis_of_surjective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:36:07.53219+00:00
-- url     : https://prove2.me/theorems/3f3f719d-52f8-4b7f-8b54-5f60170e41a1
-- title:
--   Pf: exists basis of surjective
-- statement:
--   The Pf construction uses the exists basis of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/ExistsBasisOfSurjective.lean#L21-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/ExistsBasisOfSurjective.lean#L21-L98

import Mathlib
import Definitions.hex_4d.hex_a1.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_ExistsBasisOfSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Module

theorem Formalism.MainNotions.N.Ln03.Pf.exists_basis_of_surjective {R : Type} [CommRing R] [IsLocalRing R] {m₁ m₂ : ℕ}
    (f : (Fin m₁ → R) →ₗ[R] (Fin m₂ → R)) (hf : Function.Surjective f) :
    ∃ B : Module.Basis (Fin m₂ ⊕ Fin (m₁ - m₂)) R (Fin m₁ → R),
      (∀ j, f (B (Sum.inl j)) = Pi.single j 1) ∧ ∀ j, f (B (Sum.inr j)) = 0 := by sorry
