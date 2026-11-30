-- Prove2me | Theorems.hex_3d.hex_07.Thm_GlobalTheory_FinRingNorm_exists_sq_sub_mul_sq_eq
-- name    : GlobalTheory.FinRingNorm.exists_sq_sub_mul_sq_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:55.520336+00:00
-- url     : https://prove2.me/theorems/3d0734fb-6a8f-580f-a03f-05a19cfed35d
-- title:
--   Fin Ring Norm: exists sq sub mul sq eq
-- statement:
--   The Fin Ring Norm construction uses the exists sq sub mul sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRingNormFormSurjective.lean#L103-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRingNormFormSurjective.lean#L103-L105

import Mathlib
import Definitions.hex_61.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntRing
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingNormFormSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain GlobalTheory.TauNorm Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.FinRingNorm

theorem GlobalTheory.FinRingNorm.exists_sq_sub_mul_sq_eq : ∀ (S : Type) [CommRing S] [Finite S], IsUnit (2 : S) →
    ∀ d s : S, IsUnit d → IsUnit s → ∃ a b : S, a ^ 2 - d * b ^ 2 = s := by sorry
