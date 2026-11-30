-- Prove2me | Theorems.hex_41.hex_4b.Thm_GroundTheory_Automorphic_bijective_of_injective_sesq
-- name    : GroundTheory.Automorphic.bijective_of_injective_sesq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T23:34:23.121997+00:00
-- url     : https://prove2.me/theorems/414bef37-cb78-48b7-acea-22d213b45ed6
-- title:
--   Automorphic: bijective of injective sesq
-- statement:
--   The Automorphic construction uses the bijective of injective sesq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianWitt.lean#L14-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianWitt.lean#L14-L39

import Mathlib
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
import Definitions.hex_b1.hex_51.Def_GroundTheory_AutomorphicForms_HermitianWitt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module E V] [AddCommGroup V₁] [Module E V₁]
  [AddCommGroup V₂] [Module E V₂]

theorem GroundTheory.Automorphic.bijective_of_injective_sesq [FiniteDimensional E V]
    (B : V →ₛₗ[conjHom F E] V →ₗ[E] E) (hB : Function.Injective B) : Function.Bijective B := by sorry
