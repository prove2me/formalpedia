-- Prove2me | Theorems.hex_09.hex_ee.Thm_GlobalTheory_isOpenImmersion_spec_of_quasiFinite_of_normal
-- name    : GlobalTheory.isOpenImmersion_spec_of_quasiFinite_of_normal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:28:53.636921+00:00
-- url     : https://prove2.me/theorems/09ee3dc3-8ba1-47e9-b2b9-f91e9dcb5e63
-- title:
--   Global Theory: is Open Immersion spec of quasi Finite of normal
-- statement:
--   The Global Theory construction uses the is Open Immersion spec of quasi Finite of normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionSpecOfQuasiFiniteOfNormal.lean#L50-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionSpecOfQuasiFiniteOfNormal.lean#L50-L123

import Mathlib
import Definitions.hex_2b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BijectiveAlgebraMapIntegralClosureOfBirational
import Definitions.hex_22.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionSpecOfQuasiFiniteOfNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory

theorem GlobalTheory.isOpenImmersion_spec_of_quasiFinite_of_normal {A B : Type} [CommRing A] [CommRing B]
    [IsDomain B] [IsNoetherianRing A] (φ : A →+* B)
    (hA : ∀ (𝔭 : Ideal A) [𝔭.IsPrime],
      IsDomain (Localization.AtPrime 𝔭) ∧ IsIntegrallyClosed (Localization.AtPrime 𝔭))
    (hφ : φ.FiniteType) (hqf : LocallyQuasiFinite (Spec.map (CommRingCat.ofHom φ)))
    (hV : ∃ V : (Spec (CommRingCat.of B)).Opens, Nonempty V ∧
      IsOpenImmersion (V.ι ≫ Spec.map (CommRingCat.ofHom φ))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) := by sorry
