-- Prove2me | Theorems.hex_21.hex_54.Thm_GlobalTheory_mem_span_image_of_orthogonal_rational_annihilator
-- name    : GlobalTheory.mem_span_image_of_orthogonal_rational_annihilator
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:34:05.870734+00:00
-- url     : https://prove2.me/theorems/21544a3a-fb5f-4781-a207-ae5156bb5a7c
-- title:
--   Global Theory: mem span image of orthogonal rational annihilator
-- statement:
--   The Global Theory construction uses the mem span image of orthogonal rational annihilator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanBaseChangeOfAnnihilator.lean#L7-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanBaseChangeOfAnnihilator.lean#L7-L54

import Mathlib
import Definitions.hex_d1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanBaseChangeOfAnnihilator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.mem_span_image_of_orthogonal_rational_annihilator :
    ∀ (F R : Type) [Field F] [CommRing R] [Algebra F R] (κ : Type) [Fintype κ] (A : Set (κ → F)) (x : κ → R),
    (∀ y : κ → F, (∀ a ∈ A, a ⬝ᵥ y = 0) → x ⬝ᵥ (fun i => algebraMap F R (y i)) = 0) →
    x ∈ Submodule.span R ((fun a : κ → F => fun i => algebraMap F R (a i)) '' A) := by sorry
