-- Prove2me | Theorems.hex_3c.hex_72.Thm_GlobalTheory_etale_integralClosure_tensor_of_etale_of_isIntegral
-- name    : GlobalTheory.etale_integralClosure_tensor_of_etale_of_isIntegral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:20:01.809449+00:00
-- url     : https://prove2.me/theorems/3c7214b5-87cd-5f32-83da-cc7eb56ef07d
-- title:
--   Global Theory: etale integral Closure tensor of etale of is Integral
-- statement:
--   The Global Theory construction uses the etale integral Closure tensor of etale of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegralClosureTensorOfEtaleOfIsIntegral.lean#L36-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegralClosureTensorOfEtaleOfIsIntegral.lean#L36-L55

import Mathlib
import Definitions.hex_4b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosureTensorOfEtaleOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.etale_integralClosure_tensor_of_etale_of_isIntegral :
    ∀ (S₁ K₁ T : Type) [CommRing S₁] [IsDomain S₁] [IsIntegrallyClosed S₁] [Field K₁]
    [Algebra S₁ K₁] [IsFractionRing S₁ K₁] [CommRing T] [Algebra S₁ T],
    Algebra.Etale S₁ T → Algebra.IsIntegral S₁ T →
    Algebra.Etale S₁ (integralClosure S₁ (K₁ ⊗[S₁] T)) := by sorry
