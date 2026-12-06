-- Prove2me | solution 2 for GlobalTheory.T.tensor_localization_normal_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:07:43.006827+00:00
-- url     : https://prove2.me/submissions/8e52b1d4-b732-415b-b35a-deae051f2c5c

import Mathlib
import Definitions.hex_fc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorLocalizationNormalDomain
import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_9a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorLocalizationNormalDomainStatement
import Theorems.hex_ca.hex_81.Thm_GlobalTheory_normal_atPrime_tensor_of_chart_localization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B D R : Type) [CommRing A] [CommRing B] [CommRing D] [CommRing R] [Algebra A B] [Algebra A D] [Algebra A R] (ι : D →ₐ[A] B), Function.Injective ι → (∀ b, ∃ a s : D, IsUnit (ι s) ∧ ι s * b = ι a) → ∀ (Q : Ideal (B ⊗[A] R)) [Q.IsPrime] (q : Ideal (D ⊗[A] R)) [q.IsPrime], Q.comap (Algebra.TensorProduct.map ι (AlgHom.id A R)) ≤ q → IsDomain (Localization.AtPrime q) → IsIntegrallyClosed (Localization.AtPrime q) → IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) := by
  first | exact @GlobalTheory.normal_atPrime_tensor_of_chart_localization | exact GlobalTheory.normal_atPrime_tensor_of_chart_localization | (intros; apply GlobalTheory.normal_atPrime_tensor_of_chart_localization <;> assumption)
end _root_.GlobalTheory.T
