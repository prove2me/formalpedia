-- Prove2me | Theorems.hex_14.hex_68.Thm_GlobalTheory_gramTri_form_sum_left
-- name    : GlobalTheory.gramTri_form_sum_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:28:37.536947+00:00
-- url     : https://prove2.me/theorems/146800d5-69df-424a-9b82-27135752abff
-- title:
--   Global Theory: gram Tri form sum left
-- statement:
--   The Global Theory construction uses the gram Tri form sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangular.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangular.lean#L25-L28

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_82.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetSnocTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open scoped Matrix
open GlobalTheory
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem GlobalTheory.gramTri_form_sum_left (h : HermFam K V) (σ : K →+* ℂ) (z : V) {ι : Type} (s : Finset ι)
    (f : ι → V) : h.form σ (∑ k ∈ s, f k) z = ∑ k ∈ s, h.form σ (f k) z := by sorry
