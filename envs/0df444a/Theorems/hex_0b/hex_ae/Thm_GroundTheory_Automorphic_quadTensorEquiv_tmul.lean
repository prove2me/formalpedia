-- Prove2me | Theorems.hex_0b.hex_ae.Thm_GroundTheory_Automorphic_quadTensorEquiv_tmul
-- name    : GroundTheory.Automorphic.quadTensorEquiv_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:37:22.609984+00:00
-- url     : https://prove2.me/theorems/0bae05cf-683b-58bf-8d04-ba0c4ec2e20d
-- title:
--   Automorphic: quad Tensor Equiv tmul
-- statement:
--   The Automorphic construction uses the quad Tensor Equiv tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianNormLocal.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianNormLocal.lean#L95-L97

import Mathlib
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module TensorProduct
variable {L : Type*} [Field L] (d : L) (R : Type*) [CommRing R] [Algebra L R]

theorem GroundTheory.Automorphic.quadTensorEquiv_tmul (r : R) (z : QuadraticAlgebra L d 0) :
    quadTensorEquiv d R (r ⊗ₜ z) = ⟨r * algebraMap L R z.re, r * algebraMap L R z.im⟩ := by sorry
