-- Prove2me | Theorems.hex_43.hex_e5.Thm_GlobalTheory_SpanCompare_form_sum_sum
-- name    : GlobalTheory.SpanCompare.form_sum_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:17.244993+00:00
-- url     : https://prove2.me/theorems/43e58b42-a9da-47b3-8de5-b108d7b6fe83
-- title:
--   Span Compare: form sum sum
-- statement:
--   The Span Compare construction uses the form sum sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormDecompositionComparison.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormDecompositionComparison.lean#L9-L20

import Mathlib
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeTwoMulOfForallScale
import Definitions.hex_24.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormDecompositionComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ComplexConjugate
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SpanCompare

theorem GlobalTheory.SpanCompare.form_sum_sum {n ι : Type*} [Fintype n] (H : Matrix n n ℂ) (s : Finset ι) (c : ι → ℂ)
    (v : ι → n → ℂ) :
    HermFrame.form H (∑ i ∈ s, c i • v i) (∑ j ∈ s, c j • v j) =
      ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * HermFrame.form H (v i) (v j) := by sorry
