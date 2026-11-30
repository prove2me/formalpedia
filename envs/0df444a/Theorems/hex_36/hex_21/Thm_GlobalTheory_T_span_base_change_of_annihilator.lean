-- Prove2me | Theorems.hex_36.hex_21.Thm_GlobalTheory_T_span_base_change_of_annihilator
-- name    : GlobalTheory.T.span_base_change_of_annihilator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:37:10.825621+00:00
-- url     : https://prove2.me/theorems/3621062f-5ef7-5479-8f54-6b8729ade74b
-- title:
--   T: span base change of annihilator
-- statement:
--   The T construction uses the span base change of annihilator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanBaseChangeOfAnnihilatorStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanBaseChangeOfAnnihilatorStatement.lean#L7-L10

import Mathlib
import Definitions.hex_d1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanBaseChangeOfAnnihilator
import Mathlib
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanBaseChangeOfAnnihilatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.span_base_change_of_annihilator : ∀ (F R : Type) [Field F] [CommRing R] [Algebra F R] (κ : Type) [Fintype κ] (A : Set (κ → F)) (x : κ → R),
    (∀ y : κ → F, (∀ a ∈ A, a ⬝ᵥ y = 0) → x ⬝ᵥ (fun i => algebraMap F R (y i)) = 0) →
    x ∈ Submodule.span R ((fun a : κ → F => fun i => algebraMap F R (a i)) '' A) := by sorry
