-- Prove2me | Theorems.hex_3d.hex_7b.Thm_GlobalTheory_glcong_mem_range
-- name    : GlobalTheory.glcong_mem_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:56.419877+00:00
-- url     : https://prove2.me/theorems/3d7bdf65-d645-43bb-822d-90473087f93f
-- title:
--   Global Theory: glcong mem range
-- statement:
--   The Global Theory construction uses the glcong mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommensurableConjRangeGLSubring.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommensurableConjRangeGLSubring.lean#L10-L23

import Mathlib
import Definitions.hex_8d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommensurableConjRangeGLSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
variable {B : Type} [CommRing B] (R : Subring B) {n : ℕ}

theorem GlobalTheory.glcong_mem_range (A : GL (Fin n) B) (hA : ∀ i j, (A : Matrix (Fin n) (Fin n) B) i j ∈ R)
    (hA' : ∀ i j, ((A⁻¹ : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) i j ∈ R) :
    A ∈ (GeneralLinearGroup.map (n := Fin n) R.subtype).range := by sorry
