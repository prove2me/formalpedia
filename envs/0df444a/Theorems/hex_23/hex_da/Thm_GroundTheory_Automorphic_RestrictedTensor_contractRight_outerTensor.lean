-- Prove2me | Theorems.hex_23.hex_da.Thm_GroundTheory_Automorphic_RestrictedTensor_contractRight_outerTensor
-- name    : GroundTheory.Automorphic.RestrictedTensor.contractRight_outerTensor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T01:14:58.077712+00:00
-- url     : https://prove2.me/theorems/23dabdec-8a56-4ae5-aff1-79e87914f5f0
-- title:
--   Restricted Tensor: contract Right outer Tensor
-- statement:
--   The Restricted Tensor construction uses the contract Right outer Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/TwoFactorUnique.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/TwoFactorUnique.lean#L69-L75

import Mathlib
import Definitions.hex_94.hex_08.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_TwoFactor
import Definitions.hex_57.hex_1c.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_TwoFactorUnique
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
open GroundTheory.Automorphic.RestrictedTensor
open Module Set TensorProduct
open scoped TensorProduct
variable {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
  {V₁ V₂ V₁' V₂' : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup V₁'] [Module ℂ V₁'] [AddCommGroup V₂'] [Module ℂ V₂']

theorem GroundTheory.Automorphic.RestrictedTensor.contractRight_outerTensor (π₁ : Representation ℂ M₁ V₁) (π₂ : Representation ℂ M₂ V₂)
    (l : Dual ℂ V₂) (a : M₁) (z : V₁ ⊗[ℂ] V₂) :
    contractRight l (outerTensor π₁ π₂ (a, 1) z) = π₁ a (contractRight l z) := by sorry
