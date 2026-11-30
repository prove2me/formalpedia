-- Prove2me | Theorems.hex_11.hex_be.Thm_GlobalTheory_injective_cotangentComplexBaseChange_of_forms_extend
-- name    : GlobalTheory.injective_cotangentComplexBaseChange_of_forms_extend
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:28:21.712625+00:00
-- url     : https://prove2.me/theorems/11bed0d9-b481-4994-b80d-c0de0ac52a91
-- title:
--   Global Theory: injective cotangent Complex Base Change of forms extend
-- statement:
--   The Global Theory construction uses the injective cotangent Complex Base Change of forms extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveCotangentComplexBaseChangeOfFormsExtend.lean#L6-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveCotangentComplexBaseChangeOfFormsExtend.lean#L6-L19

import Mathlib
import Definitions.hex_d6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveCotangentComplexBaseChangeOfFormsExtend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct KaehlerDifferential
open GlobalTheory

theorem GlobalTheory.injective_cotangentComplexBaseChange_of_forms_extend : ∀ (A P R K : Type) [CommRing A] [CommRing P] [CommRing R] [Field K] [Algebra A P] [Algebra A R] [Algebra P R] [IsScalarTower A P R] [Algebra R K] [Algebra P K] [IsScalarTower P R K] [Algebra A K] [IsScalarTower A P K], (∀ ℓ : RingHom.ker (algebraMap P R) →ₗ[P] K, ∃ D : Derivation A P K, ∀ i : RingHom.ker (algebraMap P R), D i = ℓ i) → Function.Injective (KaehlerDifferential.cotangentComplexBaseChange A R P K) := by sorry
