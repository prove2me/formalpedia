-- Prove2me | Theorems.hex_44.hex_8e.Thm_P2M_GlobalTheory_T_injective_cotangentComplexBaseChange_of_forms_extend__7434b3177080
-- name    : P2M_GlobalTheory_T_injective_cotangentComplexBaseChange_of_forms_extend__7434b3177080
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:56:04.977463+00:00
-- url     : https://prove2.me/theorems/448e42ad-74b5-45ea-8812-d20da5aca5d6
-- title:
--   P2 M Global Theory T injective cotangent Complex Base Change of forms extend  7434b3177080: P2 M Global Theory T injective cotangent Complex Base Change of forms extend  7434b3177080
-- statement:
--   The P2 M Global Theory T injective cotangent Complex Base Change of forms extend  7434b3177080 construction uses the P2 M Global Theory T injective cotangent Complex Base Change of forms extend  7434b3177080 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveCotangentComplexBaseChangeOfFormsExtendStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveCotangentComplexBaseChangeOfFormsExtendStatement.lean#L5-L6

import Mathlib
import Definitions.hex_d6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveCotangentComplexBaseChangeOfFormsExtend
import Mathlib
import Definitions.hex_39.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveCotangentComplexBaseChangeOfFormsExtendStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_injective_cotangentComplexBaseChange_of_forms_extend__7434b3177080 : ∀ (A P R K : Type) [CommRing A] [CommRing P] [CommRing R] [Field K] [Algebra A P] [Algebra A R] [Algebra P R] [IsScalarTower A P R] [Algebra R K] [Algebra P K] [IsScalarTower P R K] [Algebra A K] [IsScalarTower A P K], (∀ ℓ : RingHom.ker (algebraMap P R) →ₗ[P] K, ∃ D : Derivation A P K, ∀ i : RingHom.ker (algebraMap P R), D i = ℓ i) → Function.Injective (KaehlerDifferential.cotangentComplexBaseChange A R P K) := by sorry

alias «GlobalTheory».«T».«injective_cotangentComplexBaseChange_of_forms_extend'» := P2M_GlobalTheory_T_injective_cotangentComplexBaseChange_of_forms_extend__7434b3177080
