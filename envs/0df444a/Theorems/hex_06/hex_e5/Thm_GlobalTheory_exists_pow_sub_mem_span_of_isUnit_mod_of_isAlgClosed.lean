-- Prove2me | Theorems.hex_06.hex_e5.Thm_GlobalTheory_exists_pow_sub_mem_span_of_isUnit_mod_of_isAlgClosed
-- name    : GlobalTheory.exists_pow_sub_mem_span_of_isUnit_mod_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:25:43.74888+00:00
-- url     : https://prove2.me/theorems/06e54148-7629-5d1f-8abb-1f67fb349586
-- title:
--   Global Theory: exists pow sub mem span of is Unit mod of is Alg Closed
-- statement:
--   The Global Theory construction uses the exists pow sub mem span of is Unit mod of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed.lean#L67-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed.lean#L67-L108

import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_88.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.EtC
open GlobalTheory

theorem GlobalTheory.exists_pow_sub_mem_span_of_isUnit_mod_of_isAlgClosed : ∀ (k B : Type) [Field k] [IsAlgClosed k]
    [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B] (q : ℕ),
    IsUnit (q : k) → ∀ f : B, f ≠ 0 → ∀ b c : B, b * c - 1 ∈ Ideal.span {f} →
      ∃ r : B, b - r ^ q ∈ Ideal.span {f} := by sorry
