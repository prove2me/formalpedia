-- Prove2me | Theorems.hex_23.hex_b5.Thm_GlobalTheory_gramTri_form_sum_right
-- name    : GlobalTheory.gramTri_form_sum_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:22:03.062912+00:00
-- url     : https://prove2.me/theorems/23b55fe2-59a1-421f-984c-c78b66181803
-- title:
--   Global Theory: gram Tri form sum right
-- statement:
--   The Global Theory construction uses the gram Tri form sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangular.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetSnocTriangular.lean#L16-L23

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

theorem GlobalTheory.gramTri_form_sum_right (h : HermFam K V) (σ : K →+* ℂ) (x : V) {ι : Type} (s : Finset ι)
    (f : ι → V) : h.form σ x (∑ k ∈ s, f k) = ∑ k ∈ s, h.form σ x (f k) := by sorry
