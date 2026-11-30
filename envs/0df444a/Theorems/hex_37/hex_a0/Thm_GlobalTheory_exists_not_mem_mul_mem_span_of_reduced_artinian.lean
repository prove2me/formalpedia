-- Prove2me | Theorems.hex_37.hex_a0.Thm_GlobalTheory_exists_not_mem_mul_mem_span_of_reduced_artinian
-- name    : GlobalTheory.exists_not_mem_mul_mem_span_of_reduced_artinian
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:25:38.764265+00:00
-- url     : https://prove2.me/theorems/37a09e87-09dc-4227-ae64-cc9df4873304
-- title:
--   Global Theory: exists not mem mul mem span of reduced artinian
-- statement:
--   The Global Theory construction uses the exists not mem mul mem span of reduced artinian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealLocalizationEqSpanOfReducedArtinianA.lean#L6-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealLocalizationEqSpanOfReducedArtinianA.lean#L6-L29

import Mathlib
import Definitions.hex_3a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealLocalizationEqSpanOfReducedArtinianA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.exists_not_mem_mul_mem_span_of_reduced_artinian (R : Type) [CommRing R] (T : R)
    (hred : IsReduced (R ⧸ Ideal.span {T})) (hart : IsArtinianRing (R ⧸ Ideal.span {T}))
    (n : Ideal R) [n.IsPrime] (z : R) (hz : z ∈ n) :
    ∃ c : R, c ∉ n ∧ c * z ∈ Ideal.span {T} := by sorry
